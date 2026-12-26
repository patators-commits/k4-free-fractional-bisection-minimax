module

public import K4FreeFractionalBisectionMinimax.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic

@[expose] public section

theorem W5_symm : ∀ a b : Fin 6, W5Adj a b = W5Adj b a := by decide

theorem W5_irrefl : ∀ a : Fin 6, W5Adj a a = false := by decide

theorem W5_rim_triangle_free :
    ∀ a b c : Fin 6, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      W5Adj a b = true → W5Adj b c = true → W5Adj a c = true → False := by
  decide

theorem W5_K4_free :
    ∀ a b c d : Fin 6,
      W5Adj a b = true → W5Adj a c = true → W5Adj a d = true →
      W5Adj b c = true → W5Adj b d = true → W5Adj c d = true → False := by
  intro a b c d hab hac had hbc hbd hcd
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by intro h; subst h; simp [W5Adj] at hab
    have hc : c ≠ 0 := by intro h; subst h; simp [W5Adj] at hac
    have hd : d ≠ 0 := by intro h; subst h; simp [W5Adj] at had
    exact W5_rim_triangle_free b c d hb hc hd hbc hcd hbd
  · by_cases hb : b = 0
    · subst hb
      have hc : c ≠ 0 := by intro h; subst h; simp [W5Adj] at hbc
      have hd : d ≠ 0 := by intro h; subst h; simp [W5Adj] at hbd
      exact W5_rim_triangle_free a c d ha hc hd hac hcd had
    · by_cases hc : c = 0
      · subst hc
        have hd : d ≠ 0 := by intro h; subst h; simp [W5Adj] at hcd
        exact W5_rim_triangle_free a b d ha hb hd hab hbd had
      · exact W5_rim_triangle_free a b c ha hb hc hab hbc hac

theorem K3_symm : ∀ a b : Fin 3, K3Adj a b = K3Adj b a := by decide

theorem K3_irrefl : ∀ a : Fin 3, K3Adj a a = false := by decide

theorem K3_K4_free :
    ∀ a b c d : Fin 3,
      K3Adj a b = true → K3Adj a c = true → K3Adj a d = true →
      K3Adj b c = true → K3Adj b d = true → K3Adj c d = true → False := by
  decide

lemma c5_bool_corners_nat :
    ∀ u1 u2 u3 u4 u5 : Bool,
      bNat u1 + bNat u2 + bNat u3 + bNat u4 + bNat u5 ≤
        bNat u1 * bNat u2 + bNat u2 * bNat u3 + bNat u3 * bNat u4 +
        bNat u4 * bNat u5 + bNat u5 * bNat u1 + 1 + 1 := by
  decide

noncomputable section

lemma vecSum_fin3 (x : Fin 3 → ℝ) :
    vecSum x = x 0 + x 1 + x 2 := by
  change (0 : ℝ) + x 0 + x 1 + x 2 = x 0 + x 1 + x 2
  ring

lemma edgeWeight_K3 (x : Fin 3 → ℝ) :
    edgeWeight K3Adj x = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
  change (0 : ℝ) + 0 + (0 + x 0 * x 1) + (0 + x 0 * x 2 + x 1 * x 2) =
    x 0 * x 1 + x 0 * x 2 + x 1 * x 2
  ring

lemma vecSum_fin6 (x : Fin 6 → ℝ) :
    vecSum x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
  change (0 : ℝ) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 =
    x 0 + x 1 + x 2 + x 3 + x 4 + x 5
  ring

lemma edgeWeight_W5 (x : Fin 6 → ℝ) :
    edgeWeight W5Adj x =
      x 0 * (x 1 + x 2 + x 3 + x 4 + x 5) +
      (x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 1) := by
  change (0 : ℝ) + 0 +
      (0 + x 0 * x 1) +
      (0 + x 0 * x 2 + x 1 * x 2) +
      (0 + x 0 * x 3 + 0 + x 2 * x 3) +
      (0 + x 0 * x 4 + 0 + 0 + x 3 * x 4) +
      (0 + x 0 * x 5 + x 1 * x 5 + 0 + 0 + x 4 * x 5) =
      x 0 * (x 1 + x 2 + x 3 + x 4 + x 5) +
      (x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 1)
  ring

lemma hubRim_zero (a b : ℝ) : hubRim a b 0 = a := rfl

lemma hubRim_one (a b : ℝ) : hubRim a b 1 = b := rfl

lemma hubRim_two (a b : ℝ) : hubRim a b 2 = b := rfl

lemma hubRim_three (a b : ℝ) : hubRim a b 3 = b := rfl

lemma hubRim_four (a b : ℝ) : hubRim a b 4 = b := rfl

lemma hubRim_five (a b : ℝ) : hubRim a b 5 = b := rfl

lemma forall_fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) : ∀ i, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | n + 6, hv => exact absurd hv (by omega)

-- ============================================================
-- 3. Core Multilinear C_5 Vertex Lemma
-- ============================================================

lemma c5Diff_cyc (b x1 x2 x3 x4 x5 : ℝ) :
    c5Diff b x1 x2 x3 x4 x5 = c5Diff b x2 x3 x4 x5 x1 := by
  simp only [c5Diff]; ring

lemma affine_nonneg_of_bool {b t c d : ℝ} (ht0 : 0 ≤ t) (htb : t ≤ b)
    (h : ∀ u : Bool, 0 ≤ c * (if u then b else 0) + d) :
    0 ≤ c * t + d := by
  have h0 : 0 ≤ d := by simpa using h false
  have hb : 0 ≤ c * b + d := by simpa using h true
  by_cases hc : 0 ≤ c
  · nlinarith
  · nlinarith

lemma c5Diff_peel {b x1 x2 x3 x4 x5 : ℝ} (hx0 : 0 ≤ x1) (hxb : x1 ≤ b)
    (h : ∀ u : Bool, 0 ≤ c5Diff b (if u then b else 0) x2 x3 x4 x5) :
    0 ≤ c5Diff b x1 x2 x3 x4 x5 := by
  have hlin : ∀ t : ℝ, c5Diff b t x2 x3 x4 x5 =
      (x2 + x5 - b) * t +
      (x2 * x3 + x3 * x4 + x4 * x5 - b * (x2 + x3 + x4 + x5 - 2 * b)) := by
    intro t; simp only [c5Diff]; ring
  rw [hlin x1]
  apply affine_nonneg_of_bool hx0 hxb
  intro u
  rw [← hlin (if u then b else 0)]
  exact h u

lemma c5Diff_corners {b : ℝ} (u1 u2 u3 u4 u5 : Bool) :
    0 ≤ c5Diff b (if u1 then b else 0) (if u2 then b else 0)
      (if u3 then b else 0) (if u4 then b else 0) (if u5 then b else 0) := by
  have hle := c5_bool_corners_nat u1 u2 u3 u4 u5
  let k : Nat :=
    (bNat u1 * bNat u2 + bNat u2 * bNat u3 + bNat u3 * bNat u4 +
      bNat u4 * bNat u5 + bNat u5 * bNat u1 + 1 + 1) -
    (bNat u1 + bNat u2 + bNat u3 + bNat u4 + bNat u5)
  have hNat :
      bNat u1 + bNat u2 + bNat u3 + bNat u4 + bNat u5 + k =
      bNat u1 * bNat u2 + bNat u2 * bNat u3 + bNat u3 * bNat u4 +
        bNat u4 * bNat u5 + bNat u5 * bNat u1 + 1 + 1 := by
    dsimp only [k]; omega
  have hCast :
      ((bNat u1 + bNat u2 + bNat u3 + bNat u4 + bNat u5 + k : Nat) : ℝ) =
      ((bNat u1 * bNat u2 + bNat u2 * bNat u3 + bNat u3 * bNat u4 +
        bNat u4 * bNat u5 + bNat u5 * bNat u1 + 1 + 1 : Nat) : ℝ) :=
    congrArg (Nat.cast : Nat → ℝ) hNat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hCast
  have hk :
      (k : ℝ) =
      (bNat u1 : ℝ) * (bNat u2 : ℝ) + (bNat u2 : ℝ) * (bNat u3 : ℝ) +
      (bNat u3 : ℝ) * (bNat u4 : ℝ) + (bNat u4 : ℝ) * (bNat u5 : ℝ) +
      (bNat u5 : ℝ) * (bNat u1 : ℝ) -
      ((bNat u1 : ℝ) + (bNat u2 : ℝ) + (bNat u3 : ℝ) + (bNat u4 : ℝ) + (bNat u5 : ℝ) - 2) := by
    linarith
  have hv : ∀ u : Bool, (if u then b else 0) = (bNat u : ℝ) * b := by
    intro u; cases u <;> simp [bNat]
  rw [hv u1, hv u2, hv u3, hv u4, hv u5]
  have hEq :
      c5Diff b ((bNat u1 : ℝ) * b) ((bNat u2 : ℝ) * b) ((bNat u3 : ℝ) * b)
        ((bNat u4 : ℝ) * b) ((bNat u5 : ℝ) * b) =
      (k : ℝ) * (b * b) := by
    rw [hk]
    simp only [c5Diff]
    ring
  rw [hEq]
  exact mul_nonneg (Nat.cast_nonneg k) (mul_self_nonneg b)

lemma c5_edge_lower_bound {b x1 x2 x3 x4 x5 : ℝ}
    (h1 : 0 ≤ x1 ∧ x1 ≤ b) (h2 : 0 ≤ x2 ∧ x2 ≤ b) (h3 : 0 ≤ x3 ∧ x3 ≤ b)
    (h4 : 0 ≤ x4 ∧ x4 ≤ b) (h5 : 0 ≤ x5 ∧ x5 ≤ b) :
    b * (x1 + x2 + x3 + x4 + x5 - 2 * b) ≤
      x1 * x2 + x2 * x3 + x3 * x4 + x4 * x5 + x5 * x1 := by
  suffices h : 0 ≤ c5Diff b x1 x2 x3 x4 x5 by
    simp only [c5Diff] at h; linarith
  refine c5Diff_peel h1.1 h1.2 (fun u1 => ?_)
  rw [c5Diff_cyc]
  refine c5Diff_peel h2.1 h2.2 (fun u2 => ?_)
  rw [c5Diff_cyc]
  refine c5Diff_peel h3.1 h3.2 (fun u3 => ?_)
  rw [c5Diff_cyc]
  refine c5Diff_peel h4.1 h4.2 (fun u4 => ?_)
  rw [c5Diff_cyc]
  refine c5Diff_peel h5.1 h5.2 (fun u5 => ?_)
  exact c5Diff_corners u5 u1 u2 u3 u4

-- ============================================================
-- 4. Main Extremal Theorem: D(W_5, w_{57}) = 425 / 6498
-- ============================================================

lemma xB_0 : x57Balanced 0 = (16 : ℝ) / 57 := rfl

lemma xB_1 : x57Balanced 1 = (5 : ℝ) / 57 := rfl

lemma xB_2 : x57Balanced 2 = 0 := rfl

lemma xB_3 : x57Balanced 3 = (5 : ℝ) / 57 := rfl

lemma xB_4 : x57Balanced 4 = (5 : ℝ) / 114 := rfl

lemma xB_5 : x57Balanced 5 = 0 := rfl

theorem w57_isProbDist : IsProbDist w57 := by
  constructor
  · intro i
    dsimp only [w57, hubRim]
    cases i.val <;> norm_num
  · rw [vecSum_fin6]
    dsimp only [w57]
    rw [hubRim_zero, hubRim_one, hubRim_two, hubRim_three, hubRim_four, hubRim_five]
    norm_num

lemma W5_w57_half_lower {x : Fin 6 → ℝ} (hx : IsValidHalving w57 x)
    (hs : x 1 + x 2 + x 3 + x 4 + x 5 ≤ (25 : ℝ) / 114) :
    (425 : ℝ) / 6498 ≤ edgeWeight W5Adj (fun i => w57 i - x i) := by
  have hx1 : 0 ≤ x 1 ∧ x 1 ≤ 5 / 57 := by simpa [w57, hubRim_one] using hx.1 1
  have hx2 : 0 ≤ x 2 ∧ x 2 ≤ 5 / 57 := by simpa [w57, hubRim_two] using hx.1 2
  have hx3 : 0 ≤ x 3 ∧ x 3 ≤ 5 / 57 := by simpa [w57, hubRim_three] using hx.1 3
  have hx4 : 0 ≤ x 4 ∧ x 4 ≤ 5 / 57 := by simpa [w57, hubRim_four] using hx.1 4
  have hx5 : 0 ≤ x 5 ∧ x 5 ≤ 5 / 57 := by simpa [w57, hubRim_five] using hx.1 5
  have hsum : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 1 / 2 := by
    simpa [vecSum_fin6] using hx.2
  let s : ℝ := x 1 + x 2 + x 3 + x 4 + x 5
  let R : ℝ := x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 1
  have hx0eq : x 0 = 1 / 2 - s := by dsimp only [s]; linarith
  have hEy : edgeWeight W5Adj (fun i => w57 i - x i) =
      425 / 6498 + s * (23 / 114 - s) + R := by
    rw [edgeWeight_W5]
    dsimp only [w57]
    rw [hubRim_zero, hubRim_one, hubRim_two, hubRim_three, hubRim_four, hubRim_five, hx0eq]
    dsimp only [s, R]
    ring
  rw [hEy]
  by_cases hc : s ≤ (23 : ℝ) / 114
  · have hs0 : 0 ≤ s := by dsimp only [s]; linarith
    have hR0 : 0 ≤ R := by dsimp only [R]; nlinarith
    nlinarith
  · have hR : (5 / 57 : ℝ) * (s - 2 * (5 / 57)) ≤ R :=
      c5_edge_lower_bound hx1 hx2 hx3 hx4 hx5
    have hrew :
        425 / 6498 + s * (23 / 114 - s) + R =
        425 / 6498 + (25 / 114 - s) * (s - 8 / 114) +
          (R - (5 / 57) * (s - 2 * (5 / 57))) := by ring
    rw [hrew]
    have hs_hi : s ≤ 25 / 114 := hs
    nlinarith

theorem W5_w57_lower_bound :
    ∀ x : Fin 6 → ℝ, IsValidHalving w57 x → (425 : ℝ) / 6498 ≤ halvingCost W5Adj w57 x := by
  intro x hx
  by_cases hs : x 1 + x 2 + x 3 + x 4 + x 5 ≤ (25 : ℝ) / 114
  · exact le_trans (W5_w57_half_lower hx hs) (le_max_right _ _)
  · let y : Fin 6 → ℝ := fun i => w57 i - x i
    have hy : IsValidHalving w57 y := by
      constructor
      · intro i
        have hi := hx.1 i
        dsimp only [y]
        constructor <;> linarith
      · rw [vecSum_fin6]
        have hsumx : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 1 / 2 := by
          simpa [vecSum_fin6] using hx.2
        have hsumw : w57 0 + w57 1 + w57 2 + w57 3 + w57 4 + w57 5 = 1 := by
          simpa [vecSum_fin6] using w57_isProbDist.2
        dsimp only [y]
        linarith
    have hys : y 1 + y 2 + y 3 + y 4 + y 5 ≤ (25 : ℝ) / 114 := by
      dsimp only [y, w57]
      rw [hubRim_one, hubRim_two, hubRim_three, hubRim_four, hubRim_five]
      linarith
    have hlow := W5_w57_half_lower hy hys
    have hcomp : (fun i => w57 i - y i) = x := by
      funext i; dsimp only [y]; ring
    rw [hcomp] at hlow
    exact le_trans hlow (le_max_left _ _)

theorem W5_w57_exact_minimax :
    IsProbDist w57 ∧
    (∀ x : Fin 6 → ℝ, IsValidHalving w57 x → (425 : ℝ) / 6498 ≤ halvingCost W5Adj w57 x) ∧
    (IsValidHalving w57 x57Corner ∧ halvingCost W5Adj w57 x57Corner = (425 : ℝ) / 6498) ∧
    (IsValidHalving w57 x57Balanced ∧ halvingCost W5Adj w57 x57Balanced = (425 : ℝ) / 6498) := by
  refine ⟨w57_isProbDist, W5_w57_lower_bound, ?_, ?_⟩
  · constructor
    · constructor
      · intro i
        dsimp only [x57Corner, w57, hubRim]
        cases i.val <;> (constructor <;> norm_num)
      · rw [vecSum_fin6]
        dsimp only [x57Corner]
        rw [hubRim_zero, hubRim_one, hubRim_two, hubRim_three, hubRim_four, hubRim_five]
        norm_num
    · have hx0 : edgeWeight W5Adj x57Corner = 0 := by
        rw [edgeWeight_W5]
        dsimp only [x57Corner]
        rw [hubRim_zero, hubRim_one, hubRim_two, hubRim_three, hubRim_four, hubRim_five]
        norm_num
      have hy0 : edgeWeight W5Adj (fun i => w57 i - x57Corner i) = 425 / 6498 := by
        rw [edgeWeight_W5]
        norm_num [w57, x57Corner, hubRim_zero, hubRim_one, hubRim_two, hubRim_three,
          hubRim_four, hubRim_five]
      rw [halvingCost, hx0, hy0]
      exact max_eq_right (by norm_num)
  · constructor
    · constructor
      · apply forall_fin6 <;>
          norm_num [xB_0, xB_1, xB_2, xB_3, xB_4, xB_5, w57, hubRim_zero, hubRim_one,
            hubRim_two, hubRim_three, hubRim_four, hubRim_five]
      · rw [vecSum_fin6]
        norm_num [xB_0, xB_1, xB_2, xB_3, xB_4, xB_5]
    · have hxB : edgeWeight W5Adj x57Balanced = 425 / 6498 := by
        rw [edgeWeight_W5]
        norm_num [xB_0, xB_1, xB_2, xB_3, xB_4, xB_5]
      have hyB : edgeWeight W5Adj (fun i => w57 i - x57Balanced i) = 425 / 6498 := by
        rw [edgeWeight_W5]
        norm_num [xB_0, xB_1, xB_2, xB_3, xB_4, xB_5, w57, hubRim_zero, hubRim_one,
          hubRim_two, hubRim_three, hubRim_four, hubRim_five]
      rw [halvingCost, hxB, hyB, max_self]

-- ============================================================
-- 5. Discrete Blow-up: weights (64k | 10k^5), halves of size 57k
-- ============================================================

theorem W5_blowup_bisection_exact (k : Nat) :
    (∀ a : Fin 6 → Nat, (∀ i, a i ≤ w5Cap k i) →
        a 0 + a 1 + a 2 + a 3 + a 4 + a 5 = 57 * k →
        850 * k ^ 2 ≤ max (w5DiscEdges a) (w5DiscEdges (fun i => w5Cap k i - a i))) ∧
    ((∀ i, aCorner k i ≤ w5Cap k i) ∧
      aCorner k 0 + aCorner k 1 + aCorner k 2 + aCorner k 3 + aCorner k 4 + aCorner k 5
        = 57 * k ∧
      max (w5DiscEdges (aCorner k)) (w5DiscEdges (fun i => w5Cap k i - aCorner k i))
        = 850 * k ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro a hle hsum
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have h114 : (114 * (k : ℝ)) ≠ 0 := (by linarith : (0 : ℝ) < 114 * k).ne'
    obtain ⟨t, ht0, hkt⟩ : ∃ t : ℝ, 0 ≤ t ∧ (k : ℝ) * t = 1 / 114 :=
      ⟨(114 * (k : ℝ))⁻¹, by positivity, by
        have h := mul_inv_cancel₀ h114
        linear_combination (1 / 114 : ℝ) * h⟩
    have hw : ∀ i, w57 i = (w5Cap k i : ℝ) * t := by
      rintro ⟨_ | n, hn⟩
      · show (32 / 57 : ℝ) = ((64 * k : ℕ) : ℝ) * t
        push_cast
        linear_combination (-64 : ℝ) * hkt
      · show (5 / 57 : ℝ) = ((10 * k : ℕ) : ℝ) * t
        push_cast
        linear_combination (-10 : ℝ) * hkt
    have hx : IsValidHalving w57 (fun i => (a i : ℝ) * t) := by
      refine ⟨fun i => ⟨mul_nonneg (Nat.cast_nonneg _) ht0, ?_⟩, ?_⟩
      · rw [hw i]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle i) ht0
      · rw [vecSum_fin6]
        have hs : ((a 0 + a 1 + a 2 + a 3 + a 4 + a 5 : ℕ) : ℝ) = ((57 * k : ℕ) : ℝ) := by
          rw [hsum]
        push_cast at hs
        show (a 0 : ℝ) * t + (a 1 : ℝ) * t + (a 2 : ℝ) * t + (a 3 : ℝ) * t +
          (a 4 : ℝ) * t + (a 5 : ℝ) * t = 1 / 2
        linear_combination t * hs + 57 * hkt
    have hE : ∀ b : Fin 6 → ℕ,
        edgeWeight W5Adj (fun i => (b i : ℝ) * t) = (w5DiscEdges b : ℝ) * t ^ 2 := by
      intro b
      rw [edgeWeight_W5]
      simp only [w5DiscEdges, Nat.cast_add, Nat.cast_mul]
      ring
    have hy : (fun i => w57 i - (a i : ℝ) * t) =
        (fun i => ((w5Cap k i - a i : ℕ) : ℝ) * t) := by
      funext i
      rw [Nat.cast_sub (hle i), hw i]
      ring
    have hEb : edgeWeight W5Adj (fun i => ((w5Cap k i - a i : ℕ) : ℝ) * t) =
        (w5DiscEdges (fun i => w5Cap k i - a i) : ℝ) * t ^ 2 :=
      hE (fun i => w5Cap k i - a i)
    have key : ∀ A : ℕ, (425 : ℝ) / 6498 ≤ (A : ℝ) * t ^ 2 → 850 * k ^ 2 ≤ A := by
      intro A hA
      have e : (A : ℝ) * t ^ 2 * (114 * k) ^ 2 = A := by
        linear_combination (114 * (A : ℝ) * (114 * k * t + 1)) * hkt
      have hm := mul_le_mul_of_nonneg_right hA (sq_nonneg ((114 : ℝ) * k))
      rw [e] at hm
      have hc : (425 : ℝ) / 6498 * (114 * k) ^ 2 = 850 * (k : ℝ) ^ 2 := by ring
      have h2 : (850 : ℝ) * (k : ℝ) ^ 2 ≤ A := by linarith
      exact_mod_cast h2
    have h := W5_w57_lower_bound _ hx
    simp only [halvingCost] at h
    rw [hy, hE a, hEb] at h
    rcases le_max_iff.mp h with h' | h'
    · exact le_trans (key _ h') (le_max_left _ _)
    · exact le_trans (key _ h') (le_max_right _ _)
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_ | n, hn⟩
      · show 57 * k ≤ 64 * k; omega
      · show 0 ≤ 10 * k; omega
    · show 57 * k + 0 + 0 + 0 + 0 + 0 = 57 * k; omega
    · have hA : w5DiscEdges (aCorner k) = 0 := by
        show 57 * k * (0 + 0 + 0 + 0 + 0) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 = 0
        ring
      have hB : w5DiscEdges (fun i => w5Cap k i - aCorner k i) = 850 * k ^ 2 := by
        show (64 * k - 57 * k) *
            ((10 * k - 0) + (10 * k - 0) + (10 * k - 0) + (10 * k - 0) + (10 * k - 0)) +
            (10 * k - 0) * (10 * k - 0) + (10 * k - 0) * (10 * k - 0) +
            (10 * k - 0) * (10 * k - 0) + (10 * k - 0) * (10 * k - 0) +
            (10 * k - 0) * (10 * k - 0) = 850 * k ^ 2
        rw [show 64 * k - 57 * k = 7 * k by omega, Nat.sub_zero]
        ring
      rw [hA, hB]
      exact max_eq_right (Nat.zero_le _)

-- ============================================================
-- 6. Brick [B02]: Exact Minimax Value D(K_3, uniform) = 1 / 18
-- ============================================================

theorem K3_uniform_exact_minimax :
    IsProbDist wK3 ∧
    (∀ x : Fin 3 → ℝ, IsValidHalving wK3 x → (1 : ℝ) / 18 ≤ halvingCost K3Adj wK3 x) ∧
    (IsValidHalving wK3 xK3 ∧ halvingCost K3Adj wK3 xK3 = (1 : ℝ) / 18) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro _; dsimp only [wK3]; norm_num
    · rw [vecSum_fin3]; dsimp only [wK3]; norm_num
  · intro x hx
    have h0 : 0 ≤ x 0 ∧ x 0 ≤ 1 / 3 := by simpa [wK3] using hx.1 0
    have h1 : 0 ≤ x 1 ∧ x 1 ≤ 1 / 3 := by simpa [wK3] using hx.1 1
    have h2 : 0 ≤ x 2 ∧ x 2 ≤ 1 / 3 := by simpa [wK3] using hx.1 2
    have hsum : x 0 + x 1 + x 2 = 1 / 2 := by simpa [vecSum_fin3] using hx.2
    have hfx : (1 : ℝ) / 18 ≤ edgeWeight K3Adj x := by
      rw [edgeWeight_K3]
      by_cases c0 : (1 : ℝ) / 6 ≤ x 0
      · have hid : x 0 * x 1 + x 0 * x 2 + x 1 * x 2 - 1 / 18 =
            (1 / 3 - x 0) * (x 0 - 1 / 6) + x 2 * x 1 := by
          have hx1 : x 1 = 1 / 2 - x 0 - x 2 := by linarith
          rw [hx1]; ring
        nlinarith
      · by_cases c1 : (1 : ℝ) / 6 ≤ x 1
        · have hid : x 0 * x 1 + x 0 * x 2 + x 1 * x 2 - 1 / 18 =
              (1 / 3 - x 1) * (x 1 - 1 / 6) + x 0 * x 2 := by
            have hx2 : x 2 = 1 / 2 - x 0 - x 1 := by linarith
            rw [hx2]; ring
          nlinarith
        · have c2 : (1 : ℝ) / 6 ≤ x 2 := by linarith
          have hid : x 0 * x 1 + x 0 * x 2 + x 1 * x 2 - 1 / 18 =
              (1 / 3 - x 2) * (x 2 - 1 / 6) + x 0 * x 1 := by
            have hx0 : x 0 = 1 / 2 - x 1 - x 2 := by linarith
            rw [hx0]; ring
          nlinarith
    exact le_trans hfx (le_max_left _ _)
  · constructor
    · constructor
      · intro ⟨v, hv⟩
        match v with
        | 0 => dsimp only [xK3, wK3]; constructor <;> norm_num
        | 1 => dsimp only [xK3, wK3]; constructor <;> norm_num
        | 2 => dsimp only [xK3, wK3]; constructor <;> norm_num
        | _ + 3 => exfalso; omega
      · rw [vecSum_fin3]; dsimp only [xK3]; norm_num
    · dsimp only [halvingCost]
      have hx0 : edgeWeight K3Adj xK3 = 1 / 18 := by
        rw [edgeWeight_K3]; dsimp only [xK3]; norm_num
      have hy0 : edgeWeight K3Adj (fun i => wK3 i - xK3 i) = 1 / 18 := by
        rw [edgeWeight_K3]; dsimp only [wK3, xK3]; norm_num
      rw [hx0, hy0, max_self]

-- ============================================================
-- 7. Exploit [K01]: Exact Resolution for W_5 Whole-Hub Halving
-- ============================================================

lemma sqrt69_bounds :
    0 ≤ Real.sqrt 69 ∧ Real.sqrt 69 ^ 2 = 69 ∧
    8 < Real.sqrt 69 ∧ Real.sqrt 69 < 9 ∧ 23 < 3 * Real.sqrt 69 := by
  have h0 : 0 ≤ Real.sqrt 69 := Real.sqrt_nonneg 69
  have h2 : Real.sqrt 69 ^ 2 = 69 := Real.sq_sqrt (by norm_num)
  refine ⟨h0, h2, ?_, ?_, ?_⟩
  · have hpos : 0 < (Real.sqrt 69 - 8) * (Real.sqrt 69 + 8) := by nlinarith
    nlinarith
  · have hpos : 0 < (9 - Real.sqrt 69) * (9 + Real.sqrt 69) := by nlinarith
    nlinarith
  · have hpos : 0 < (3 * Real.sqrt 69 - 23) * (3 * Real.sqrt 69 + 23) := by nlinarith
    nlinarith

set_option maxHeartbeats 800000 in

theorem W5_K01_exact_refutation :
    IsProbDist wK01 ∧
    (IsValidHalving wK01 (fun i => wK01 i / 2) ∧
      halvingCost W5Adj wK01 (fun i => wK01 i / 2) = 575 / 8464) ∧
    (∀ x : Fin 6 → ℝ, IsValidHalving wK01 x → x 0 = aK01 →
      (3 * Real.sqrt 69 - 5) / 368 ≤ halvingCost W5Adj wK01 x) ∧
    (IsValidHalving wK01 xK01Whole ∧ xK01Whole 0 = aK01 ∧
      halvingCost W5Adj wK01 xK01Whole = (3 * Real.sqrt 69 - 5) / 368) ∧
    ((453 : ℝ) / 100000 < (3 * Real.sqrt 69 - 5) / 368 - 496 / 10000) := by
  have ⟨h0, h2, h8, h9, h23⟩ := sqrt69_bounds
  have ha0 : 0 ≤ aK01 := by dsimp only [aK01]; linarith
  have hb0 : 0 ≤ bK01 := by dsimp only [bK01, aK01]; linarith
  have hrem0 : 0 ≤ (1 : ℝ) / 2 - aK01 - 2 * bK01 := by dsimp only [bK01, aK01]; linarith
  have hremb : (1 : ℝ) / 2 - aK01 - 2 * bK01 ≤ bK01 := by dsimp only [bK01, aK01]; linarith
  have hval_whole :
      aK01 * (1 / 2 - aK01) + bK01 * (1 / 2 - aK01 - 2 * bK01) =
        (3 * Real.sqrt 69 - 5) / 368 := by
    have hpoly :
        aK01 * (1 / 2 - aK01) + bK01 * (1 / 2 - aK01 - 2 * bK01) -
          (3 * Real.sqrt 69 - 5) / 368 =
        -(22 / 33856 : ℝ) * (Real.sqrt 69 ^ 2 - 69) := by
      dsimp only [bK01, aK01]; ring
    rw [h2] at hpoly; linarith
  have hw0 : ∀ i, 0 ≤ wK01 i :=
    forall_fin6 (P := fun i => 0 ≤ wK01 i) ha0 hb0 hb0 hb0 hb0 hb0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · exact hw0
    · rw [vecSum_fin6]
      dsimp only [wK01]
      rw [hubRim_zero, hubRim_one, hubRim_two, hubRim_three, hubRim_four, hubRim_five]
      dsimp only [bK01, aK01]; ring
  · constructor
    · constructor
      · intro i
        constructor <;> linarith only [hw0 i]
      · rw [vecSum_fin6]
        dsimp only [wK01]
        rw [hubRim_zero, hubRim_one, hubRim_two, hubRim_three, hubRim_four, hubRim_five]
        dsimp only [bK01, aK01]; ring
    · have hval : edgeWeight W5Adj (fun i => wK01 i / 2) = 575 / 8464 := by
        have hpoly :
            edgeWeight W5Adj (fun i => wK01 i / 2) - 575 / 8464 =
              -(5 / 33856 : ℝ) * (Real.sqrt 69 ^ 2 - 69) := by
          rw [edgeWeight_W5]
          dsimp only [wK01]
          rw [hubRim_zero, hubRim_one, hubRim_two, hubRim_three, hubRim_four, hubRim_five]
          dsimp only [bK01, aK01]; ring
        rw [h2] at hpoly; linarith
      have hsym : (fun i => wK01 i - wK01 i / 2) = (fun i => wK01 i / 2) := by
        funext i; ring
      dsimp only [halvingCost]
      rw [hsym, hval, max_self]
  · intro x hx hx0
    have hx1 : 0 ≤ x 1 ∧ x 1 ≤ bK01 := by simpa [wK01, hubRim_one] using hx.1 1
    have hx2 : 0 ≤ x 2 ∧ x 2 ≤ bK01 := by simpa [wK01, hubRim_two] using hx.1 2
    have hx3 : 0 ≤ x 3 ∧ x 3 ≤ bK01 := by simpa [wK01, hubRim_three] using hx.1 3
    have hx4 : 0 ≤ x 4 ∧ x 4 ≤ bK01 := by simpa [wK01, hubRim_four] using hx.1 4
    have hx5 : 0 ≤ x 5 ∧ x 5 ≤ bK01 := by simpa [wK01, hubRim_five] using hx.1 5
    have hsum : x 1 + x 2 + x 3 + x 4 + x 5 = 1 / 2 - aK01 := by
      have h := hx.2
      rw [vecSum_fin6, hx0] at h
      linarith
    have hR := c5_edge_lower_bound hx1 hx2 hx3 hx4 hx5
    rw [hsum] at hR
    have hfx : (3 * Real.sqrt 69 - 5) / 368 ≤ edgeWeight W5Adj x := by
      rw [edgeWeight_W5, hx0, hsum, ← hval_whole]
      exact add_le_add (le_refl _) hR
    exact le_trans hfx (le_max_left _ _)
  · have p0 : xK01Whole 0 = aK01 := rfl
    have p1 : xK01Whole 1 = bK01 := rfl
    have p2 : xK01Whole 2 = 0 := rfl
    have p3 : xK01Whole 3 = bK01 := rfl
    have p4 : xK01Whole 4 = 1 / 2 - aK01 - 2 * bK01 := rfl
    have p5 : xK01Whole 5 = 0 := rfl
    refine ⟨?_, p0, ?_⟩
    · constructor
      · apply forall_fin6
        · exact ⟨ha0, le_rfl⟩
        · exact ⟨hb0, le_rfl⟩
        · exact ⟨le_rfl, hb0⟩
        · exact ⟨hb0, le_rfl⟩
        · exact ⟨hrem0, hremb⟩
        · exact ⟨le_rfl, hb0⟩
      · rw [vecSum_fin6, p0, p1, p2, p3, p4, p5]
        ring
    · have hxW : edgeWeight W5Adj xK01Whole = (3 * Real.sqrt 69 - 5) / 368 := by
        rw [edgeWeight_W5, p0, p1, p2, p3, p4, p5, ← hval_whole]
        ring
      have hyW : edgeWeight W5Adj (fun i => wK01 i - xK01Whole i) = 5 / 184 := by
        have hpoly :
            edgeWeight W5Adj (fun i => wK01 i - xK01Whole i) - 5 / 184 =
              -(2 / 33856 : ℝ) * (Real.sqrt 69 ^ 2 - 69) := by
          simp only [edgeWeight_W5, p0, p1, p2, p3, p4, p5, wK01,
            hubRim_zero, hubRim_one, hubRim_two, hubRim_three,
            hubRim_four, hubRim_five]
          dsimp only [bK01, aK01]
          ring
        rw [h2] at hpoly
        linarith only [hpoly]
      rw [halvingCost, hxW, hyW]
      exact max_eq_left (by linarith only [h23])
  · have hpos : (0 : ℝ) <
        (300000 * Real.sqrt 69 - 2491984) * (300000 * Real.sqrt 69 + 2491984) := by
      nlinarith only [h2]
    have hsum_pos : (0 : ℝ) < 300000 * Real.sqrt 69 + 2491984 := by
      linarith only [h0]
    have h3 : (2491984 : ℝ) < 300000 * Real.sqrt 69 := by
      by_contra hn
      have hm := mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (not_lt.mp hn)) hsum_pos.le
      exact (not_le_of_gt hpos) hm
    linarith only [h3]

end
