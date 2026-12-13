-- trureturing-ref: ed2c3c6f54ae3e4adf6c5ac08af82245008a021f
import Target
import D5.S3.ArithSums.DebskiBarrycadeOmittedElementRefutation

private theorem partialSums_eq (mu : ℕ → ℕ) :
    debskiBarrycadePartialSums mu =
      D5.S3.ArithSums.DebskiBarrycadeOmittedElementRefutation.partialSums mu := by
  rfl

private theorem rows_eq (r k : ℕ) :
    debskiBarrycadeRow r k =
      D5.S3.ArithSums.DebskiBarrycadeOmittedElementRefutation.row r k := by
  induction r using Nat.strong_induction_on generalizing k with
  | h r ihR =>
    induction k using Nat.strong_induction_on with
    | h k ihK =>
      have hcurrent (i : Fin k) :
          debskiBarrycadeRow r i =
            D5.S3.ArithSums.DebskiBarrycadeOmittedElementRefutation.row r i :=
        ihK i.val i.isLt
      have hsum :
          (∑ i : Fin k, debskiBarrycadeRow r i) =
            ∑ i : Fin k, D5.S3.ArithSums.DebskiBarrycadeOmittedElementRefutation.row r i :=
        Finset.sum_congr rfl (fun i _ => hcurrent i)
      have hfor (a : ℕ) :
          (∀ i : Fin k, debskiBarrycadeRow r i ≠ a) ↔
            (∀ i : Fin k,
              D5.S3.ArithSums.DebskiBarrycadeOmittedElementRefutation.row r i ≠ a) := by
        constructor
        · intro ha i
          simpa only [← hcurrent i] using ha i
        · intro ha i
          simpa only [hcurrent i] using ha i
      have hunion :
          (⋃ j : {j // j < r},
            debskiBarrycadePartialSums (fun n => debskiBarrycadeRow j.1 n)) =
          (⋃ j : {j // j < r},
            D5.S3.ArithSums.DebskiBarrycadeOmittedElementRefutation.partialSums
              (fun n => D5.S3.ArithSums.DebskiBarrycadeOmittedElementRefutation.row j.1 n)) := by
        apply Set.iUnion_congr
        intro j
        rw [partialSums_eq]
        congr 1
        funext n
        exact ihR j.1 j.2 n
      rw [debskiBarrycadeRow.eq_1,
        D5.S3.ArithSums.DebskiBarrycadeOmittedElementRefutation.row.eq_1]
      congr 1
      ext a
      simp only [Set.mem_ofPred_eq, hfor a, hsum, hunion]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.ArithSums.DebskiBarrycadeOmittedElementRefutation.result
  simpa only [wishpool_target_prop,
    D5.S3.ArithSums.DebskiBarrycadeOmittedElementRefutation.claim, rows_eq] using h
