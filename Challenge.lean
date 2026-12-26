module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic

@[expose] public section

def W5Adj (i j : Fin 6) : Bool :=
  let a := i.val
  let b := j.val
  (a == 0 && b != 0) ||
  (b == 0 && a != 0) ||
  (a != 0 && b != 0 &&
    (a + 1 == b || b + 1 == a || (a == 1 && b == 5) || (a == 5 && b == 1)))

def K3Adj (i j : Fin 3) : Bool := i.val != j.val

def bNat (u : Bool) : Nat := if u then 1 else 0

def w5Cap (k : Nat) (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 64 * k
  | _ => 10 * k

def w5DiscEdges (a : Fin 6 → Nat) : Nat :=
  a 0 * (a 1 + a 2 + a 3 + a 4 + a 5) +
  a 1 * a 2 + a 2 * a 3 + a 3 * a 4 + a 4 * a 5 + a 5 * a 1

def aCorner (k : Nat) (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 57 * k
  | _ => 0

-- ============================================================
-- 2. General Weighted Graph Fractional Halving Specification
-- ============================================================

noncomputable section

def vecSumAux {n : Nat} (x : Fin n → ℝ) : (k : Nat) → k ≤ n → ℝ
  | 0, _ => 0
  | k + 1, hk => vecSumAux x k (Nat.le_of_succ_le hk) + x ⟨k, hk⟩

def vecSum {n : Nat} (x : Fin n → ℝ) : ℝ :=
  vecSumAux x n (Nat.le_refl n)

def sumColAux {n : Nat} (f : Fin n → Fin n → ℝ) (k : Fin n) : (j : Nat) → j ≤ n → ℝ
  | 0, _ => 0
  | j + 1, hj => sumColAux f k j (Nat.le_of_succ_le hj) + f ⟨j, hj⟩ k

def sumUpperAux {n : Nat} (f : Fin n → Fin n → ℝ) : (k : Nat) → k ≤ n → ℝ
  | 0, _ => 0
  | k + 1, hk =>
      sumUpperAux f k (Nat.le_of_succ_le hk) +
      sumColAux f ⟨k, hk⟩ k (Nat.le_of_succ_le hk)

def edgeWeight {n : Nat} (adj : Fin n → Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  sumUpperAux (fun i j => match adj i j with | true => x i * x j | false => 0)
    n (Nat.le_refl n)

def IsProbDist {n : Nat} (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ vecSum w = 1

def IsValidHalving {n : Nat} (w x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ vecSum x = (1 : ℝ) / 2

def halvingCost {n : Nat} (adj : Fin n → Fin n → Bool) (w x : Fin n → ℝ) : ℝ :=
  max (edgeWeight adj x) (edgeWeight adj (fun i => w i - x i))

def hubRim (a b : ℝ) (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => a
  | _ => b

def c5Diff (b x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  x1 * x2 + x2 * x3 + x3 * x4 + x4 * x5 + x5 * x1 -
    b * (x1 + x2 + x3 + x4 + x5 - 2 * b)

def w57 : Fin 6 → ℝ := hubRim ((32 : ℝ) / 57) ((5 : ℝ) / 57)

def x57Corner : Fin 6 → ℝ := hubRim ((1 : ℝ) / 2) 0

def x57Balanced (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => (16 : ℝ) / 57
  | 1 => (5 : ℝ) / 57
  | 3 => (5 : ℝ) / 57
  | 4 => (5 : ℝ) / 114
  | _ => 0

def wK3 (_ : Fin 3) : ℝ := (1 : ℝ) / 3

def xK3 (i : Fin 3) : ℝ :=
  match i.val with
  | 0 => (1 : ℝ) / 3
  | 1 => (1 : ℝ) / 6
  | _ => 0

theorem K3_uniform_exact_minimax :
    IsProbDist wK3 ∧
    (∀ x : Fin 3 → ℝ, IsValidHalving wK3 x → (1 : ℝ) / 18 ≤ halvingCost K3Adj wK3 x) ∧
    (IsValidHalving wK3 xK3 ∧ halvingCost K3Adj wK3 xK3 = (1 : ℝ) / 18) := by
  sorry

def aK01 : ℝ := (69 - 5 * Real.sqrt 69) / 184

def bK01 : ℝ := (1 - aK01) / 5

def wK01 : Fin 6 → ℝ := hubRim aK01 bK01

def xK01Whole (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => aK01
  | 1 => bK01
  | 3 => bK01
  | 4 => (1 : ℝ) / 2 - aK01 - 2 * bK01
  | _ => 0

theorem W5_K01_exact_refutation :
    IsProbDist wK01 ∧
    (IsValidHalving wK01 (fun i => wK01 i / 2) ∧
      halvingCost W5Adj wK01 (fun i => wK01 i / 2) = 575 / 8464) ∧
    (∀ x : Fin 6 → ℝ, IsValidHalving wK01 x → x 0 = aK01 →
      (3 * Real.sqrt 69 - 5) / 368 ≤ halvingCost W5Adj wK01 x) ∧
    (IsValidHalving wK01 xK01Whole ∧ xK01Whole 0 = aK01 ∧
      halvingCost W5Adj wK01 xK01Whole = (3 * Real.sqrt 69 - 5) / 368) ∧
    ((453 : ℝ) / 100000 < (3 * Real.sqrt 69 - 5) / 368 - 496 / 10000) := by
  sorry

end
