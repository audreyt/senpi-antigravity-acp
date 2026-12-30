import Base

# A positive gate result, or just the login entry point. No call authority is granted here.
def advertise(allowed: Bool, needs_opt_in: Bool) -> Bool:
  allowed || needs_opt_in
