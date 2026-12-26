/**
 * Pure JSONC comment and trailing-comma stripper verified with LemmaScript 0.6.24 (--backend=dafny).
 * Matches PR #7440 `0d04f966b0` settings.jsonc handling without RegExp or node:* dependencies.
 */

export type JsoncStripResult =
  | { readonly tag: "ok"; readonly text: string }
  | { readonly tag: "error"; readonly reason: string };

function isJsonWhitespaceCode(code: number): boolean {
  //@ verify
  //@ pure
  return code === 32 || code === 9 || code === 10 || code === 13;
}

function stripCommentsPreserveLines(input: string): JsoncStripResult {
  //@ verify
  //@ ensures \result.tag === "ok" ==> \result.text.length === input.length
  //@ ensures \result.tag === "error" ==> \result.reason === "unterminated-block-comment"
  let out = "";
  let i = 0;
  let inString = false;
  let escaped = false;
  const n = input.length;

  while (i < n) {
    //@ invariant 0 <= i && i <= n
    //@ invariant out.length === i
    //@ decreases n - i
    const c = input.charCodeAt(i);
    if (inString) {
      out = out + input.slice(i, i + 1);
      if (escaped) {
        escaped = false;
      } else if (c === 92) {
        escaped = true;
      } else if (c === 34) {
        inString = false;
      }
      i = i + 1;
    } else if (c === 34) {
      inString = true;
      out = out + input.slice(i, i + 1);
      i = i + 1;
    } else if (c === 47 && i + 1 < n && input.charCodeAt(i + 1) === 47) {
      out = out + "  ";
      i = i + 2;
      while (i < n && input.charCodeAt(i) !== 10 && input.charCodeAt(i) !== 13) {
        //@ invariant 0 <= i && i <= n
        //@ invariant out.length === i
        //@ decreases n - i
        out = out + " ";
        i = i + 1;
      }
    } else if (c === 47 && i + 1 < n && input.charCodeAt(i + 1) === 42) {
      out = out + "  ";
      i = i + 2;
      let closed = false;
      while (i < n && !closed) {
        //@ invariant 0 <= i && i <= n
        //@ invariant out.length === i
        //@ decreases n - i
        const bc = input.charCodeAt(i);
        if (bc === 42 && i + 1 < n && input.charCodeAt(i + 1) === 47) {
          out = out + "  ";
          i = i + 2;
          closed = true;
        } else {
          if (bc === 10 || bc === 13) {
            out = out + input.slice(i, i + 1);
          } else {
            out = out + " ";
          }
          i = i + 1;
        }
      }
      if (!closed) {
        return { tag: "error", reason: "unterminated-block-comment" };
      }
    } else {
      out = out + input.slice(i, i + 1);
      i = i + 1;
    }
  }

  return { tag: "ok", text: out };
}

function stripTrailingCommas(clean: string): string {
  //@ verify
  //@ ensures \result.length === clean.length
  let out = "";
  let i = 0;
  let inString = false;
  let escaped = false;
  const n = clean.length;

  while (i < n) {
    //@ invariant 0 <= i && i <= n
    //@ invariant out.length === i
    //@ decreases n - i
    const c = clean.charCodeAt(i);
    if (inString) {
      out = out + clean.slice(i, i + 1);
      if (escaped) {
        escaped = false;
      } else if (c === 92) {
        escaped = true;
      } else if (c === 34) {
        inString = false;
      }
      i = i + 1;
    } else if (c === 34) {
      inString = true;
      out = out + clean.slice(i, i + 1);
      i = i + 1;
    } else if (c === 44) {
      let j = i + 1;
      while (j < n && isJsonWhitespaceCode(clean.charCodeAt(j))) {
        //@ invariant i + 1 <= j && j <= n
        //@ decreases n - j
        j = j + 1;
      }
      if (j < n && (clean.charCodeAt(j) === 125 || clean.charCodeAt(j) === 93)) {
        out = out + " ";
      } else {
        out = out + clean.slice(i, i + 1);
      }
      i = i + 1;
    } else {
      out = out + clean.slice(i, i + 1);
      i = i + 1;
    }
  }

  return out;
}

export function stripJsoncCommentsAndTrailingCommas(input: string): JsoncStripResult {
  //@ verify
  //@ ensures \result.tag === "ok" ==> \result.text.length <= input.length
  //@ ensures \result.tag === "error" ==> \result.reason === "unterminated-block-comment"
  const noBom = input.length > 0 && input.charCodeAt(0) === 0xfeff ? input.slice(1) : input;
  const commentFree = stripCommentsPreserveLines(noBom);
  if (commentFree.tag === "error") {
    return commentFree;
  }
  return { tag: "ok", text: stripTrailingCommas(commentFree.text) };
}

export function hasUnterminatedBlockComment(input: string): boolean {
  //@ verify
  //@ ensures input.length < 2 ==> !\result
  const n = input.length;
  if (n < 2) {
    return false;
  }
  let i = 0;
  let inString = false;
  let escaped = false;
  while (i < n) {
    //@ invariant 0 <= i && i <= n
    //@ decreases n - i
    const c = input.charCodeAt(i);
    if (inString) {
      if (escaped) {
        escaped = false;
      } else if (c === 92) {
        escaped = true;
      } else if (c === 34) {
        inString = false;
      }
      i = i + 1;
    } else if (c === 34) {
      inString = true;
      i = i + 1;
    } else if (c === 47 && i + 1 < n && input.charCodeAt(i + 1) === 47) {
      i = i + 2;
      while (i < n && input.charCodeAt(i) !== 10 && input.charCodeAt(i) !== 13) {
        //@ invariant 0 <= i && i <= n
        //@ decreases n - i
        i = i + 1;
      }
    } else if (c === 47 && i + 1 < n && input.charCodeAt(i + 1) === 42) {
      i = i + 2;
      let closed = false;
      while (i < n && !closed) {
        //@ invariant 0 <= i && i <= n
        //@ decreases n - i
        if (input.charCodeAt(i) === 42 && i + 1 < n && input.charCodeAt(i + 1) === 47) {
          i = i + 2;
          closed = true;
        } else {
          i = i + 1;
        }
      }
      if (!closed) {
        return true;
      }
    } else {
      i = i + 1;
    }
  }
  return false;
}
