import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.BigOperators

open scoped BigOperators
open Set

def debskiBarrycadePartialSums (mu : ℕ → ℕ) : Set ℕ :=
  {s | ∃ k, s = ∑ i ∈ Finset.range (k + 1), mu i}

noncomputable def debskiBarrycadeRow : ℕ → ℕ → ℕ
  | r, k => sInf {a | 0 < a ∧ (∀ i : Fin k, debskiBarrycadeRow r i ≠ a) ∧
      (∑ i : Fin k, debskiBarrycadeRow r i) + a ∉
        ⋃ j : {j // j < r}, debskiBarrycadePartialSums (fun n => debskiBarrycadeRow j.1 n)}
termination_by r k => (r, k)
decreasing_by
  · exact Prod.Lex.right _ i.isLt
  · exact Prod.Lex.left _ _ j.2
  · exact Prod.Lex.right _ i.2

def wishpool_target_prop : Prop := ∀ i : ℕ, 3 ≤ i → ∀ n : ℕ,
  IsLeast {m : ℕ | 0 < m ∧ ∀ k, debskiBarrycadeRow (i - 1) k ≠ m} n → debskiBarrycadeRow (i - 1) 0 = n + 1
