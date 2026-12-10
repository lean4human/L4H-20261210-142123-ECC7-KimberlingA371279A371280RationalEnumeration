import Mathlib

def KimberlingRationalEnumeration.firstRetentionAux : List ℚ → List ℚ → List ℚ
  | _, [] => []
  | seen, x :: xs =>
      if x ∈ seen then KimberlingRationalEnumeration.firstRetentionAux seen xs
      else x :: KimberlingRationalEnumeration.firstRetentionAux (x :: seen) xs

def KimberlingRationalEnumeration.firstRetention (xs : List ℚ) : List ℚ := KimberlingRationalEnumeration.firstRetentionAux [] xs

def KimberlingRationalEnumeration.pairList (xs : List ℚ) : List ℚ :=
  xs.flatMap (fun x => xs.map (fun y => x / (1 + y)))

def KimberlingRationalEnumeration.freshTail (xs : List ℚ) : List ℚ :=
  KimberlingRationalEnumeration.firstRetention ((KimberlingRationalEnumeration.pairList xs).filter (fun z => z ∉ xs))

def KimberlingRationalEnumeration.nextList (xs : List ℚ) : List ℚ := xs ++ KimberlingRationalEnumeration.freshTail xs

def KimberlingRationalEnumeration.cumulative : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => KimberlingRationalEnumeration.nextList (KimberlingRationalEnumeration.cumulative n)

def KimberlingRationalEnumeration.block : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => KimberlingRationalEnumeration.freshTail (KimberlingRationalEnumeration.cumulative n)

def KimberlingRationalEnumeration.generation : ℕ → List ℚ
  | 0 => []
  | n + 1 => KimberlingRationalEnumeration.block n

def KimberlingRationalEnumeration.Occurs (r : ℚ) (position : ℕ × ℕ) : Prop :=
  0 < position.1 ∧ 0 < position.2 ∧
  position.2 ≤ (KimberlingRationalEnumeration.generation position.1).length ∧
  (KimberlingRationalEnumeration.generation position.1)[position.2 - 1]? = some r

/-- Kimberling’s conjecture in OEIS A371279, Comments. -/
def wishpool_target_prop : Prop :=
  ∀ r : ℚ, 0 < r → r ≤ 1 →
    ∃! position : ℕ × ℕ, KimberlingRationalEnumeration.Occurs r position
