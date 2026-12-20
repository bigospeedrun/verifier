def bump (n : Nat) : Nat := n + 1 + 0
theorem goal : bump 2 + 2 = 5 := by decide
