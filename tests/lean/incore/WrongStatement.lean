def bump (n : Nat) : Nat := n + 1
theorem goal : bump 2 + 2 = 2 + 3 := by decide
