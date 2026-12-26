import B2R
import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Finset.Card

open B2R

namespace SenpiProtocolMathlib

/-- Severity rank on `ErrClass`: `ErrOther < ErrRateLimit < ErrAuth < ErrAborted`. -/
def errRank : ErrClass → Nat
  | ErrClass.ErrOther => 0
  | ErrClass.ErrRateLimit => 1
  | ErrClass.ErrAuth => 2
  | ErrClass.ErrAborted => 3

theorem errRank_injective : Function.Injective errRank := by
  intro a b h
  cases a <;> cases b <;> simp [errRank] at h ⊢

instance : DecidableEq ErrClass := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

instance : DecidableEq HttpRoute := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-- Total linear severity order lifted from `errRank`. -/
instance : LinearOrder ErrClass :=
  LinearOrder.lift' errRank errRank_injective

/-- Bounded order with bottom `ErrOther` and top `ErrAborted`. -/
instance : BoundedOrder ErrClass where
  top := ErrClass.ErrAborted
  le_top c := by
    change errRank c ≤ errRank ErrClass.ErrAborted
    cases c <;> decide
  bot := ErrClass.ErrOther
  bot_le c := by
    change errRank ErrClass.ErrOther ≤ errRank c
    cases c <;> decide

theorem err_severity_chain :
    ErrClass.ErrOther < ErrClass.ErrRateLimit ∧
      ErrClass.ErrRateLimit < ErrClass.ErrAuth ∧
      ErrClass.ErrAuth < ErrClass.ErrAborted := by
  change (errRank ErrClass.ErrOther < errRank ErrClass.ErrRateLimit) ∧
    (errRank ErrClass.ErrRateLimit < errRank ErrClass.ErrAuth) ∧
    (errRank ErrClass.ErrAuth < errRank ErrClass.ErrAborted)
  decide

/-- Turning on any fault flag can never decrease the classified error severity. -/
theorem classify_error_monotone
    {a₁ a₂ u₁ u₂ r₁ r₂ : Bool}
    (ha : a₁ ≤ a₂) (hu : u₁ ≤ u₂) (hr : r₁ ≤ r₂) :
    classify_error a₁ u₁ r₁ ≤ classify_error a₂ u₂ r₂ := by
  change errRank (classify_error a₁ u₁ r₁) ≤ errRank (classify_error a₂ u₂ r₂)
  cases a₁ <;> cases a₂ <;> cases u₁ <;> cases u₂ <;> cases r₁ <;> cases r₂ <;>
    first
    | exact absurd ha (by decide)
    | exact absurd hu (by decide)
    | exact absurd hr (by decide)
    | decide

/-- Canonical fault-flag triple representing an `ErrClass`. -/
def errFlags : ErrClass → Bool × Bool × Bool
  | ErrClass.ErrAborted => (true, false, false)
  | ErrClass.ErrAuth => (false, true, false)
  | ErrClass.ErrRateLimit => (false, false, true)
  | ErrClass.ErrOther => (false, false, false)

/-- Classification is a left inverse to `errFlags` (hence idempotent). -/
theorem classify_error_retract (c : ErrClass) :
    let f := errFlags c
    classify_error f.1 f.2.1 f.2.2 = c := by
  cases c <;> rfl

theorem classify_error_idempotent (a u r : Bool) :
    let c := classify_error a u r
    let f := errFlags c
    classify_error f.1 f.2.1 f.2.2 = c :=
  classify_error_retract (classify_error a u r)

/-- `classify_error` is a join-semilattice homomorphism from `(Bool³, ||)` to `(ErrClass, max)`. -/
theorem classify_error_join (a₁ u₁ r₁ a₂ u₂ r₂ : Bool) :
    max (classify_error a₁ u₁ r₁) (classify_error a₂ u₂ r₂) =
      classify_error (a₁ || a₂) (u₁ || u₂) (r₁ || r₂) := by
  cases a₁ <;> cases u₁ <;> cases r₁ <;> cases a₂ <;> cases u₂ <;> cases r₂ <;>
    first
    | exact max_eq_left (by change errRank _ ≤ errRank _; decide)
    | exact max_eq_right (by change errRank _ ≤ errRank _; decide)

/-- Batch cardinality of kept conversations equals the disjoint sum of aborted and rate-limited counts. -/
theorem kept_conversations_card_eq_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (err : ι → ErrClass) :
    (s.filter (fun i => keep_conversation_on_error (err i) = true)).card =
      (s.filter (fun i => err i = ErrClass.ErrAborted)).card +
      (s.filter (fun i => err i = ErrClass.ErrRateLimit)).card := by
  have hdisj :
      Disjoint
        (s.filter (fun i => err i = ErrClass.ErrAborted))
        (s.filter (fun i => err i = ErrClass.ErrRateLimit)) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter] at hi₁ hi₂
    have hEq : ErrClass.ErrAborted = ErrClass.ErrRateLimit := hi₁.2.symm.trans hi₂.2
    cases hEq
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_union]
  cases h : err i <;> simp [keep_conversation_on_error]

/-- Any batch containing only auth or other errors keeps zero conversations. -/
theorem auth_or_other_batch_zero_kept {ι : Type*}
    (s : Finset ι) (err : ι → ErrClass)
    (h : ∀ i ∈ s, err i = ErrClass.ErrAuth ∨ err i = ErrClass.ErrOther) :
    (s.filter (fun i => keep_conversation_on_error (err i) = true)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rcases h i hi with hAuth | hOther
  · rw [hAuth, law_auth_never_keeps_conversation]
    decide
  · rw [hOther, law_other_never_keeps_conversation]
    decide

/-- Packaged HTTP bridge request parameters after path & pre-body auth checks. -/
structure BridgeHttpReq where
  method : HttpMethod
  bodyStatus : BodyReadStatus
  authPost : Bool
  jsonOk : Bool
  rpcValid : Bool
  hasId : Bool
  mcpMethod : McpMethod
  toolNameOk : Bool

def evalBridgeRoute (pathOk authPre : Bool) (req : BridgeHttpReq) : HttpRoute :=
  route_bridge_http pathOk authPre req.method req.bodyStatus
    req.authPost req.jsonOk req.rpcValid req.hasId req.mcpMethod req.toolNameOk

/-- Pre-body `401` dominance across an arbitrary finite batch of HTTP requests. -/
theorem unauthed_pre_batch_all_401 {ι : Type*}
    (s : Finset ι) (req : ι → BridgeHttpReq) :
    (s.filter (fun i => evalBridgeRoute true false (req i) = HttpRoute.Route401)).card = s.card := by
  have hEq :
      s.filter (fun i => evalBridgeRoute true false (req i) = HttpRoute.Route401) = s := by
    rw [Finset.filter_eq_self]
    intro i _
    exact law_unauthed_pre_always_401 (req i).method (req i).bodyStatus
      (req i).authPost (req i).jsonOk (req i).rpcValid (req i).hasId
      (req i).mcpMethod (req i).toolNameOk
  rw [hEq]

/-- Zero requests in an unauthenticated pre-body batch can ever reach `tools/call`. -/
theorem unauthed_pre_batch_zero_tools_call {ι : Type*}
    (s : Finset ι) (req : ι → BridgeHttpReq) :
    (s.filter (fun i => evalBridgeRoute true false (req i) = HttpRoute.RouteRpcToolsCall)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have h401 : evalBridgeRoute true false (req i) = HttpRoute.Route401 :=
    law_unauthed_pre_always_401 (req i).method (req i).bodyStatus
      (req i).authPost (req i).jsonOk (req i).rpcValid (req i).hasId
      (req i).mcpMethod (req i).toolNameOk
  rw [h401]
  intro hEq
  cases hEq

end SenpiProtocolMathlib

#print axioms SenpiProtocolMathlib.err_severity_chain
#print axioms SenpiProtocolMathlib.classify_error_monotone
#print axioms SenpiProtocolMathlib.classify_error_idempotent
#print axioms SenpiProtocolMathlib.classify_error_join
#print axioms SenpiProtocolMathlib.kept_conversations_card_eq_sum
#print axioms SenpiProtocolMathlib.auth_or_other_batch_zero_kept
#print axioms SenpiProtocolMathlib.unauthed_pre_batch_all_401
#print axioms SenpiProtocolMathlib.unauthed_pre_batch_zero_tools_call
