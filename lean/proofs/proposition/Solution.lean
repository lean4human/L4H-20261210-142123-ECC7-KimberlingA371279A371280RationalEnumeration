-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S3.Arith.CounterSequences.KimberlingA371279

open D5.S3.Arith.CounterSequences

private theorem kimberling_firstRetentionAux_eq (seen xs : List ℚ) :
    KimberlingRationalEnumeration.firstRetentionAux seen xs =
      KimberlingA371279.firstRetentionAux seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : x ∈ seen
      · simp only [KimberlingRationalEnumeration.firstRetentionAux,
          KimberlingA371279.firstRetentionAux, ite_eq_left hx, ih]
      · simp only [KimberlingRationalEnumeration.firstRetentionAux,
          KimberlingA371279.firstRetentionAux, ite_eq_right hx, ih]

private theorem kimberling_freshTail_eq (xs : List ℚ) :
    KimberlingRationalEnumeration.freshTail xs = KimberlingA371279.freshTail xs := by
  simp only [KimberlingRationalEnumeration.freshTail, KimberlingA371279.freshTail,
    KimberlingRationalEnumeration.firstRetention, KimberlingA371279.firstRetention,
    KimberlingRationalEnumeration.pairList, KimberlingA371279.pairList,
    kimberling_firstRetentionAux_eq]

private theorem kimberling_cumulative_eq (n : ℕ) :
    KimberlingRationalEnumeration.cumulative n = KimberlingA371279.cumulative n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [KimberlingRationalEnumeration.cumulative, KimberlingA371279.cumulative,
        KimberlingRationalEnumeration.nextList, KimberlingA371279.nextList,
        kimberling_freshTail_eq, ih]

private theorem kimberling_generation_eq (n : ℕ) :
    KimberlingRationalEnumeration.generation n = KimberlingA371279.generation n := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
          simp only [KimberlingRationalEnumeration.generation, KimberlingA371279.generation,
            KimberlingRationalEnumeration.block, KimberlingA371279.block,
            kimberling_freshTail_eq, kimberling_cumulative_eq]

private theorem kimberling_occurs_iff (r : ℚ) (position : ℕ × ℕ) :
    KimberlingRationalEnumeration.Occurs r position ↔
      KimberlingA371279.Occurs r position := by
  simp only [KimberlingRationalEnumeration.Occurs, KimberlingA371279.Occurs,
    kimberling_generation_eq]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro r hr hr1
  obtain ⟨position, hPosition, hUnique⟩ := KimberlingA371279.result.2.2.2.1 r hr hr1
  refine ⟨position, (kimberling_occurs_iff r position).2 hPosition, ?_⟩
  intro other hOther
  exact hUnique other ((kimberling_occurs_iff r other).1 hOther)
