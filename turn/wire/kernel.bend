import Base

# agy 1.6.4: call_mcp_tool uses kind=execute. Only its bound bags are authoritative.
def bridge(lazy: Bool, bags: Bool, direct: Bool, execute: Bool) -> Bool:
  match lazy:
    case True{}:
      bags
    case False{}:
      direct && Bool.not(execute)
