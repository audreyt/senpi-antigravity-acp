import Base

# The wire supplies deep JSON equality. A single present bag is checked separately.
def agree(paired: Bool, names: Bool, same: Bool) -> Bool:
  Bool.not(paired) || (names && same)

# A legacy permission may omit Arguments. An explicit object always binds exactly.
def binds(strict: Bool, stated: Bool, same: Bool) -> Bool:
  same || Bool.not(strict || stated)

# A legacy host can receive MCP directly until the first permission of this prompt.
def release(active: Bool, strict: Bool, requested: Bool, found: Bool) -> Bool:
  active && (found || Bool.not(strict || requested))
