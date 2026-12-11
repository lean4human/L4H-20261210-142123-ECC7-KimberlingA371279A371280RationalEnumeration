-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S3.Arith.CounterSequences.KimberlingA371279

open D5.S3.Arith.CounterSequences

namespace KimberlingRationalEnumeration

private theorem firstRetentionAux_eq_upstream (seen xs : List ℚ) :
    firstRetentionAux seen xs = KimberlingA371279.firstRetentionAux seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : x ∈ seen
      · simp only [firstRetentionAux, KimberlingA371279.firstRetentionAux, if_pos hx, ih]
      · simp only [firstRetentionAux, KimberlingA371279.firstRetentionAux, if_neg hx, ih]

private theorem freshTail_eq_upstream (xs : List ℚ) :
    freshTail xs = KimberlingA371279.freshTail xs := by
  simp only [freshTail, KimberlingA371279.freshTail, firstRetention,
    KimberlingA371279.firstRetention, pairList, KimberlingA371279.pairList,
    firstRetentionAux_eq_upstream]

private theorem cumulative_eq_upstream (n : ℕ) :
    cumulative n = KimberlingA371279.cumulative n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [cumulative, KimberlingA371279.cumulative, nextList, KimberlingA371279.nextList,
        freshTail_eq_upstream, ih]

private theorem generation_eq_upstream (n : ℕ) :
    generation n = KimberlingA371279.generation n := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
          simp only [generation, KimberlingA371279.generation, block, KimberlingA371279.block,
            freshTail_eq_upstream, cumulative_eq_upstream]

private theorem occurs_iff_upstream (r : ℚ) (position : ℕ × ℕ) :
    Occurs r position ↔ KimberlingA371279.Occurs r position := by
  simp only [Occurs, KimberlingA371279.Occurs, generation_eq_upstream]

end KimberlingRationalEnumeration

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro r hr hr1
  obtain ⟨position, hPosition, hUnique⟩ := KimberlingA371279.result.2.2.2.1 r hr hr1
  refine ⟨position, (KimberlingRationalEnumeration.occurs_iff_upstream r position).2 hPosition, ?_⟩
  intro other hOther
  exact hUnique other ((KimberlingRationalEnumeration.occurs_iff_upstream r other).1 hOther)
