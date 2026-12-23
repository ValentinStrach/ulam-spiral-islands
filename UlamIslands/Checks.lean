/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UlamIslands.Defs

/-! Finite computations, checked by the kernel (`decide +kernel`, no `native_decide`). -/
@[expose] public section

namespace UlamIslands

set_option maxRecDepth 100000
/-- Finite computations, checked by the kernel (`decide +kernel`, no `native_decide`). -/
theorem small_ok : smallCheck = true := by decide +kernel
theorem bigA_ok : bigCheckA = true := by decide +kernel
theorem bigB_ok : bigCheckB = true := by decide +kernel

end UlamIslands
