import Lean
import Blaster.Optimize.Env

open Lean Meta Blaster.Optimize


namespace Blaster

/-! ## Lemmas validating the normalization and simplifications on `Int` -/

protected theorem int_not_lt_of_lt {a b : Int} (h : a < b) : ¬ b < a := by
  apply (Int.lt_asymm h)

protected theorem int_not_lt_right_of_eq {a b : Int} (h : a = b) : ¬ b < a := by
  apply (Int.not_lt_of_ge (Int.le_of_eq h))

protected theorem int_not_lt_left_of_eq {a b : Int} (h : a = b) : ¬ a < b := by
  apply (Int.not_lt_of_ge (Int.le_of_eq (eq_comm.1 h)))

protected theorem int_not_eq_of_lt_left {a b : Int} (h : a < b) : ¬ a = b := by
  unfold Not; intro h1; have h2 := Blaster.int_not_lt_left_of_eq h1; contradiction

protected theorem int_not_eq_of_lt_right {a b : Int} (h : b < a) : ¬ a = b := by
  unfold Not; intro h1; have h2 := Blaster.int_not_lt_right_of_eq h1; contradiction

protected theorem int_not_zero_eq_of_lt_zero {a : Int} (h : a < 0) : ¬ 0 = a := by
  unfold Not; intro h1; rw [h1] at h; simp at *

protected theorem int_not_zero_eq_of_zero_lt {a : Int} (h : 0 < a) : ¬ 0 = a := by
  unfold Not; intro h1; rw [h1] at h; simp at *

protected theorem sub_min_int_of_eq (N1 N2 a b : Int) (h : N1 + a = N2 + b) :
    N1 - min N1 N2 + a = N2 - min N1 N2 + b := by
    by_cases h : N1 ≤ N2 <;> simp [Int.min_def, h] <;> omega

protected theorem int_ediv_gcd_norm (N1 N2 x M1 M2 : Int)
    (h1 : N1 / ↑(N1.gcd N2) = M1) (h2 : N2 / ↑(N1.gcd N2) = M2) :
    N1 * x / N2 = M1 * x / M2 := by
  subst h1 h2
  rcases Nat.eq_zero_or_pos (N1.gcd N2) with h0 | hpos
  · rw [Int.gcd_eq_zero_iff] at h0; obtain ⟨rfl, rfl⟩ := h0
    simp only [Int.zero_mul, Int.ediv_zero, Int.gcd_self, Int.natAbs_zero, Int.cast_ofNat_Int]
  · have hg : 0 < (↑(N1.gcd N2) : Int) := by exact_mod_cast hpos
    have h1 : (↑(N1.gcd N2) : Int) ∣ N1 := Int.gcd_dvd_left N1 N2
    have h2 : (↑(N1.gcd N2) : Int) ∣ N2 := Int.gcd_dvd_right N1 N2
    generalize (↑(N1.gcd N2) : Int) = g at hg h1 h2 ⊢
    have hg0 : g ≠ 0 := by omega
    obtain ⟨a1, rfl⟩ := h1; obtain ⟨a2, rfl⟩ := h2
    rw [Int.mul_ediv_cancel_left _ hg0, Int.mul_ediv_cancel_left _ hg0,
        Int.mul_assoc, Int.mul_ediv_mul_of_pos _ _ hg]

protected theorem int_tdiv_gcd_norm (N1 N2 x M1 M2 : Int)
    (h1 : N1.tdiv ↑(N1.gcd N2) = M1) (h2 : N2.tdiv ↑(N1.gcd N2) = M2) :
    (N1 * x).tdiv N2 = (M1 * x).tdiv M2 := by
  subst h1 h2
  rcases Nat.eq_zero_or_pos (N1.gcd N2) with h0 | hpos
  · rw [Int.gcd_eq_zero_iff] at h0; obtain ⟨rfl, rfl⟩ := h0
    simp only [Int.zero_mul, Int.tdiv_zero, Int.gcd_self, Int.natAbs_zero, Int.cast_ofNat_Int]
  · have hg : 0 < (↑(N1.gcd N2) : Int) := by exact_mod_cast hpos
    have h1 : (↑(N1.gcd N2) : Int) ∣ N1 := Int.gcd_dvd_left N1 N2
    have h2 : (↑(N1.gcd N2) : Int) ∣ N2 := Int.gcd_dvd_right N1 N2
    generalize (↑(N1.gcd N2) : Int) = g at hg h1 h2 ⊢
    have hg0 : g ≠ 0 := by omega
    obtain ⟨a1, rfl⟩ := h1; obtain ⟨a2, rfl⟩ := h2
    rw [Int.mul_tdiv_cancel_left _ hg0, Int.mul_tdiv_cancel_left _ hg0,
        Int.mul_assoc, Int.mul_tdiv_mul_of_pos _ _ hg]

protected theorem int_fdiv_gcd_norm (N1 N2 x M1 M2 : Int)
    (h1 : N1.fdiv ↑(N1.gcd N2) = M1) (h2 : N2.fdiv ↑(N1.gcd N2) = M2) :
    (N1 * x).fdiv N2 = (M1 * x).fdiv M2 := by
  subst h1 h2
  rcases Nat.eq_zero_or_pos (N1.gcd N2) with h0 | hpos
  · rw [Int.gcd_eq_zero_iff] at h0; obtain ⟨rfl, rfl⟩ := h0
    simp only [Int.zero_mul, Int.fdiv_zero, Int.gcd_self, Int.natAbs_zero, Int.cast_ofNat_Int]
  · have hg : 0 < (↑(N1.gcd N2) : Int) := by exact_mod_cast hpos
    have h1 : (↑(N1.gcd N2) : Int) ∣ N1 := Int.gcd_dvd_left N1 N2
    have h2 : (↑(N1.gcd N2) : Int) ∣ N2 := Int.gcd_dvd_right N1 N2
    generalize (↑(N1.gcd N2) : Int) = g at hg h1 h2 ⊢
    have hg0 : g ≠ 0 := by omega
    obtain ⟨a1, rfl⟩ := h1; obtain ⟨a2, rfl⟩ := h2
    rw [Int.mul_fdiv_cancel_left _ hg0, Int.mul_fdiv_cancel_left _ hg0,
        Int.mul_assoc, Int.mul_fdiv_mul_of_pos _ _ hg]

protected theorem int_emod_mul_zero (N1 N2 x : Int) (h : N1 % N2 = 0) : N1 * x % N2 = 0 := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
  exact Int.emod_eq_zero_of_dvd ⟨k * x, by rw [hk, Int.mul_assoc]⟩

protected theorem int_tmod_mul_zero (N1 N2 x : Int) (h : N1 % N2 = 0) : (N1 * x).tmod N2 = 0 := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
  exact Int.tmod_eq_zero_of_dvd ⟨k * x, by rw [hk, Int.mul_assoc]⟩

protected theorem int_fmod_mul_zero (N1 N2 x : Int) (h : N1 % N2 = 0) : (N1 * x).fmod N2 = 0 := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
  exact Int.fmod_eq_zero_of_dvd ⟨k * x, by rw [hk, Int.mul_assoc]⟩

/-! Lemma to validate normalization rule `e1 ≤ e2 ==> ¬ (e2 < e1) (if Type(e1) = Int)`. -/
protected theorem int_le_eq_not_lt (a b : Int) : (a ≤ b) = (¬ (b < a)) :=
  propext ⟨fun h hlt => absurd (Int.lt_of_lt_of_le hlt h) (Int.lt_irrefl b), Int.not_lt.mp⟩

/-! Lemma to validate normalization rule `LE.le ==> λ x y => ¬ (y < x) (if Type(x) = Int)`. -/
protected theorem int_le_fun_eq : (LE.le : Int → Int → Prop) = fun x y => ¬ (y < x) :=
  funext fun a => funext fun b => Blaster.int_le_eq_not_lt a b

/-! Lemma to validate normalization rule `Int.le ==> ≤`. -/
protected theorem int_le_eq_le : Int.le = (LE.le : Int → Int → Prop) := rfl

/-! Lemma to validate simplification rule `Int.toNat (Int.neg (Int.ofNat e)) ===> 0`. -/
protected theorem int_toNat_neg_ofNat (n : Nat) : Int.toNat (-(Int.ofNat n)) = 0 :=
  match n with
  | 0 => rfl
  | _ + 1 => rfl

/-! Lemma to validate normalization rule `Int.negSucc n ==> Int.neg (Int.ofNat (1 + n))`. -/
protected theorem int_negSucc_eq (n : Nat) : Int.negSucc n = -(Int.ofNat (1 + n)) :=
  Nat.add_comm n 1 ▸ rfl

/-! Lemma to validate normalization rule `Int.negSucc ==> λ n => Int.neg (Int.ofNat (1 + n))`. -/
protected theorem int_negSucc_fun_eq : Int.negSucc = fun n => -(Int.ofNat (1 + n)) :=
  funext Blaster.int_negSucc_eq

/-! Lemma to validate simplification rule `N1 + -(N2 + n) ==> (N1 "-" N2) + -n`. -/
protected theorem int_add_neg_add (a b c : Int) : a + -(b + c) = (a - b) + -c := by omega

/-! Lemma to validate simplification rule `n * n^m ===> n ^ (m + 1)`. -/
protected theorem int_mul_pow_eq (a : Int) (m : Nat) : a * a ^ m = a ^ (1 + m) := by
  rw [Nat.add_comm]; exact (Int.pow_succ' a m).symm

/-! ## Lemmas validating the `optimizeLT` simplification and normalization rules on `Int` -/

/-! Lemma to validate simplification rule `e < e ==> False`. -/
protected theorem int_lt_self_eq_false (a : Int) : (a < a) = False :=
  propext ⟨fun h => by omega, False.elim⟩

/-! Lemma to validate constant fold `N1 < N2 ==> True (if N1 "<" N2)`. -/
protected theorem int_lt_eq_true (a b : Int) (h : decide (a < b) = true) : (a < b) = True :=
  eq_true (of_decide_eq_true h)

/-! Lemma to validate constant fold `N1 < N2 ==> False (if ¬ (N1 "<" N2))`. -/
protected theorem int_lt_eq_false (a b : Int) (h : decide (a < b) = false) : (a < b) = False :=
  eq_false (of_decide_eq_false h)

/-! Lemma to validate normalization rule `0 < -e ==> e < 0`. -/
protected theorem int_zero_lt_neg_eq_lt_zero (a : Int) : (0 < -a) = (a < 0) := propext (by omega)

/-! Lemma to validate simplification rule `N + e < e ==> False (if N > 0)`. -/
protected theorem int_add_pos_lt_self_eq_false (a n : Int) (h : decide (0 < n) = true) :
    (n + a < a) = False := by
  have : 0 < n := of_decide_eq_true h
  exact propext ⟨fun h => by omega, False.elim⟩

/-! Lemma to validate simplification rule `N + e < e ==> True (if N < 0)`. -/
protected theorem int_add_neg_lt_self_eq_true (a n : Int) (h : decide (n < 0) = true) :
    (n + a < a) = True := by
  have : n < 0 := of_decide_eq_true h
  exact propext ⟨fun _ => trivial, fun _ => by omega⟩

/-! Lemma to validate simplification rule `e < N + e ==> True (if N > 0)`. -/
protected theorem int_lt_add_pos_eq_true (a n : Int) (h : decide (0 < n) = true) :
    (a < n + a) = True := by
  have : 0 < n := of_decide_eq_true h
  exact propext ⟨fun _ => trivial, fun _ => by omega⟩

/-! Lemma to validate simplification rule `e < N + e ==> False (if N < 0)`. -/
protected theorem int_lt_add_neg_eq_false (a n : Int) (h : decide (n < 0) = true) :
    (a < n + a) = False := by
  have : n < 0 := of_decide_eq_true h
  exact propext ⟨fun h => by omega, False.elim⟩

/-! Lemma to validate simplification rule `N1 + a < N2 ==> a < N2 "-" N1`. -/
protected theorem int_add_const_lt_eq_lt_sub (a n1 n2 m : Int) (h : n2 - n1 = m) :
    (n1 + a < n2) = (a < m) := by
  subst h
  exact propext (by omega)

/-! Lemma to validate simplification rule `N1 < N2 + a ==> N1 "-" N2 < a`. -/
protected theorem int_const_lt_add_eq_sub_lt (a n1 n2 m : Int) (h : n1 - n2 = m) :
    (n1 < n2 + a) = (m < a) := by
  subst h
  exact propext (by omega)

/-! Lemma to validate simplification rule
    `N1 + a < N2 + b ==> N1 "-" min(N1, N2) + a < N2 "-" min(N1, N2) + b`.
    `m1` and `m2` are the (already reduced) constants `N1 "-" min(N1, N2)` and
    `N2 "-" min(N1, N2)`, so the reconstructed goal matches the optimizer output literally. -/
protected theorem int_add_both_lt (a b n1 n2 m1 m2 : Int)
    (h1 : n1 - min n1 n2 = m1) (h2 : n2 - min n1 n2 = m2) :
    (n1 + a < n2 + b) = (m1 + a < m2 + b) := by
  subst h1 h2; exact propext (by omega)

/-! Lemma to validate normalization rule `a < 1 + b ==> ¬ (b < a)`. -/
protected theorem int_lt_one_add_eq_not_lt (a b : Int) : (a < 1 + b) = (¬ (b < a)) :=
  propext (by omega)

/-! Lemma to validate simplification rule `Int.neg e1 < Int.neg e2 ==> e2 < e1`. -/
protected theorem int_neg_lt_neg (a b : Int) : (-a < -b) = (b < a) :=
  propext Int.neg_lt_neg_iff

/-! Lemma to validate simplification rule `Int.ofNat e1 < Int.ofNat e2 ==> e1 < e2`. -/
protected theorem int_ofNat_lt_ofNat (a b : Nat) : (Int.ofNat a < Int.ofNat b) = (a < b) :=
  propext Int.ofNat_lt

/-! ## Lemmas validating the hypothesis-context `optimizeLT` reductions on `Int`.
    Bridges converting the three stored hypothesis forms (`0 < b`, `0 = b`, `¬ (b < 0)`)
    into the canonical `0 ≤ b` consumed by the reconstruction lemmas below. -/
protected theorem int_le_of_zero_lt (b : Int) (h : 0 < b) : 0 ≤ b := Int.le_of_lt h

protected theorem int_le_of_zero_eq (b : Int) (h : 0 = b) : 0 ≤ b := Int.le_of_eq h

protected theorem int_le_of_not_lt_zero (b : Int) (h : ¬ (b < 0)) : 0 ≤ b := Int.not_lt.mp h

/-! Lemma to validate simplification rule `a + b < a ==> False (if 0 ≤ b)`. -/
protected theorem int_add_lt_self_eq_false_of_nonneg (a b : Int) (h : 0 ≤ b) :
    (a + b < a) = False := propext ⟨fun hlt => by omega, False.elim⟩

/-! Lemma to validate simplification rule `b + a < a ==> False (if 0 ≤ b)`. -/
protected theorem int_add_lt_self_right_eq_false_of_nonneg (a b : Int) (h : 0 ≤ b) :
    (b + a < a) = False := propext ⟨fun hlt => by omega, False.elim⟩

/-! Lemma to validate simplification rule `a + b < a ==> True (if b < 0)`. -/
protected theorem int_add_lt_self_eq_true_of_neg (a b : Int) (h : b < 0) :
    (a + b < a) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩

/-! Lemma to validate simplification rule `b + a < a ==> True (if b < 0)`. -/
protected theorem int_add_lt_self_right_eq_true_of_neg (a b : Int) (h : b < 0) :
    (b + a < a) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩

/-! Bridges converting the three stored hypothesis forms (`e < 0`, `0 = e`, `¬ (0 < e)`)
    into the canonical `e ≤ 0` consumed by the reconstruction lemmas below. -/
protected theorem int_le_zero_of_lt_zero (e : Int) (h : e < 0) : e ≤ 0 := Int.le_of_lt h

protected theorem int_le_zero_of_zero_eq (e : Int) (h : 0 = e) : e ≤ 0 := Int.le_of_eq h.symm

protected theorem int_le_zero_of_not_zero_lt (e : Int) (h : ¬ (0 < e)) : e ≤ 0 := Int.not_lt.mp h

/-! Lemma to validate simplification rule `a < a + b ==> False (if b ≤ 0)`. -/
protected theorem int_lt_add_self_eq_false_of_nonpos (a b : Int) (h : b ≤ 0) :
    (a < a + b) = False := propext ⟨fun hlt => by omega, False.elim⟩

/-! Lemma to validate simplification rule `a < b + a ==> False (if b ≤ 0)`. -/
protected theorem int_lt_add_self_right_eq_false_of_nonpos (a b : Int) (h : b ≤ 0) :
    (a < b + a) = False := propext ⟨fun hlt => by omega, False.elim⟩

/-! Lemma to validate simplification rule `a < a + b ==> True (if 0 < b)`. -/
protected theorem int_lt_add_self_eq_true_of_pos (a b : Int) (h : 0 < b) :
    (a < a + b) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩

/-! Lemma to validate simplification rule `a < b + a ==> True (if 0 < b)`. -/
protected theorem int_lt_add_self_right_eq_true_of_pos (a b : Int) (h : 0 < b) :
    (a < b + a) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩

/-! Lemmas to validate simplification rule `0 < x + y ==> True / False` from the signs of
    `x` and `y` in the hypothesis context. -/
protected theorem int_zero_lt_add_eq_true_of_nonneg_pos (x y : Int) (hx : 0 ≤ x) (hy : 0 < y) :
    (0 < x + y) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩

protected theorem int_zero_lt_add_eq_true_of_pos_nonneg (x y : Int) (hx : 0 < x) (hy : 0 ≤ y) :
    (0 < x + y) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩

protected theorem int_zero_lt_add_eq_false_of_nonpos_neg (x y : Int) (hx : x ≤ 0) (hy : y < 0) :
    (0 < x + y) = False := propext ⟨fun hlt => by omega, False.elim⟩

protected theorem int_zero_lt_add_eq_false_of_neg_nonpos (x y : Int) (hx : x < 0) (hy : y ≤ 0) :
    (0 < x + y) = False := propext ⟨fun hlt => by omega, False.elim⟩

/-! Lemmas to validate simplification rule `x + y < 0 ==> False / True` from the signs of
    `x` and `y` in the hypothesis context. -/
protected theorem int_add_lt_zero_eq_false_of_nonneg_pos (x y : Int) (hx : 0 ≤ x) (hy : 0 < y) :
    (x + y < 0) = False := propext ⟨fun hlt => by omega, False.elim⟩

protected theorem int_add_lt_zero_eq_false_of_pos_nonneg (x y : Int) (hx : 0 < x) (hy : 0 ≤ y) :
    (x + y < 0) = False := propext ⟨fun hlt => by omega, False.elim⟩

protected theorem int_add_lt_zero_eq_true_of_nonpos_neg (x y : Int) (hx : x ≤ 0) (hy : y < 0) :
    (x + y < 0) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩

protected theorem int_add_lt_zero_eq_true_of_neg_nonpos (x y : Int) (hx : x < 0) (hy : y ≤ 0) :
    (x + y < 0) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩

/-! Lemma to validate simplification rule `N < e ==> False (if ¬ (N - 1 < e))`. -/
protected theorem int_lt_false_of_not_pred_lt (n e : Int) (h : ¬ (n - 1 < e)) :
    (n < e) = False := propext ⟨fun hlt => by omega, False.elim⟩


/-! ## Lemmas validating the simplification rules on equality negation rules:
  - `0 = -e ==> 0 = e`
  - `-e1 = -e2 ==> e1 = e2`
  - `0 = x * y ==> False (if x ≠ 0 ∧ y ≠ 0 in hyps)`
  - `0 = x + y ==> False (same-sign x , y)`
-/
protected theorem zero_eq_int (e : Int) : (0 = -e) = (0 = e) := by
  apply propext
  rw [← Int.neg_zero, Int.neg_inj]
  exact Eq.to_iff rfl

protected theorem int_neg_eq (a b : Int) : (-a = -b) = (a = b) := by
  apply propext
  exact Int.neg_inj

/-! Lemmas to validate the simplification rules on `Int` constructors of `optimizeEq`
    (`Int.ofNat e1 = Int.ofNat e2 ==> e1 = e2` is the core `Int.ofNat.injEq`):
  - `Int.ofNat e1 = Int.neg (Int.ofNat e2) ==> 0 = e1 ∧ 0 = e2`
  - `Int.negSucc N = Int.neg (Int.ofNat e) ==> (N "+" 1) = e`
  - `Int.negSucc N = Int.neg e ==> Int.ofNat (N "+" 1) = e`
  `m` is the (already reduced) constant `N "+" 1`, so the reconstructed goal matches the optimizer
  output literally. -/
protected theorem int_ofNat_eq_neg_ofNat (a b : Nat) :
    (Int.ofNat a = -Int.ofNat b) = (0 = a ∧ 0 = b) := by
  rw [Int.ofNat_eq_coe, Int.ofNat_eq_coe]; exact propext (by omega)

protected theorem int_negSucc_eq_neg_ofNat (n m a : Nat) (h : n + 1 = m) :
    (Int.negSucc n = -Int.ofNat a) = (m = a) := by
  subst h; rw [Int.negSucc_eq, Int.ofNat_eq_coe]; exact propext (by omega)

protected theorem int_negSucc_eq_neg (n m : Nat) (a : Int) (h : n + 1 = m) :
    (Int.negSucc n = -a) = (Int.ofNat m = a) := by
  subst h; rw [Int.negSucc_eq, Int.ofNat_eq_coe]; exact propext (by omega)

protected theorem int_mul_eq_false_of_ne (a b : Int) (h1 : ¬ (0 = a)) (h2 : ¬ (0 = b)) :
  (0 = a * b) = False := by
  apply propext
  rw [iff_false, ← ne_eq]
  have h1 : a ≠ 0 := Ne.symm h1
  have h2 : b ≠ 0 := Ne.symm h2
  exact (Int.mul_ne_zero h1 h2).symm

protected theorem int_add_eq_false_of_gt (a b : Int) (h1 : 0 < a) (h2 : 0 < b) : (0 = a + b) = False := by
  apply propext
  simp only [iff_false]
  omega

protected theorem int_add_eq_false_of_lt (a b : Int) (h1 : a < 0) (h2:  b < 0) : (0 = a + b) = False := by
  apply propext
  simp only [iff_false]
  omega

/-! ## Wrappers lemmas for `Int div theorems using normalized hypothesis -/
protected theorem int_ediv_self (n : Int) (h : ¬ (0 = n)): n / n = 1 := by
  have h1 : n ≠ 0 := Ne.symm h
  exact Int.ediv_self h1

protected theorem int_mul_ediv_cancel (a b : Int) (h : ¬ (0 = b)) :
    a * b / b = a := by
  have h1 : b ≠ 0 := Ne.symm h
  exact Int.mul_ediv_cancel a h1

protected theorem int_mul_ediv_cancel_left (a b : Int) (h : ¬ (0 = a)) :
    a * b / a = b := by
  have h1 : a ≠ 0 := Ne.symm h
  exact Int.mul_ediv_cancel_left b h1

protected theorem int_tdiv_self (n : Int) (h : ¬ (0 = n)): Int.tdiv n n = 1 := by
  have h1 : n ≠ 0 := Ne.symm h
  exact Int.tdiv_self h1

protected theorem int_mul_tdiv_cancel (a b : Int) (h : ¬ (0 = b)) :
    Int.tdiv (a * b) b = a := by
  have h1 : b ≠ 0 := Ne.symm h
  exact Int.mul_tdiv_cancel a h1

protected theorem int_mul_tdiv_cancel_left (a b : Int) (h : ¬ (0 = a)) :
    Int.tdiv (a * b) a = b := by
  have h1 : a ≠ 0 := Ne.symm h
  exact Int.mul_tdiv_cancel_left b h1

protected theorem int_fdiv_self (n : Int) (h : ¬ (0 = n)): Int.fdiv n n = 1 := by
  have h1 : n ≠ 0 := Ne.symm h
  exact Int.fdiv_self h1

protected theorem int_mul_fdiv_cancel (a b : Int) (h : ¬ (0 = b)) :
    Int.fdiv (a * b) b = a := by
  have h1 : b ≠ 0 := Ne.symm h
  exact Int.mul_fdiv_cancel a h1

protected theorem int_mul_fdiv_cancel_left (a b : Int) (h : ¬ (0 = a)) :
    Int.fdiv (a * b) a = b := by
  have h1 : a ≠ 0 := Ne.symm h
  exact Int.mul_fdiv_cancel_left b h1

/-! Lemma to validate simplification rule `(n /ₜ N1) /ₜ N2 ==> n /ₜ (N1 * N2)` -/
protected theorem int_tdiv_mul_lit (n N1 N2 M: Int) (h: N1 * N2 = M) :
    Int.tdiv (Int.tdiv n N1) N2 = Int.tdiv n M := by
  subst h
  rcases Int.eq_nat_or_neg n with ⟨a, ha | ha⟩ <;>
  rcases Int.eq_nat_or_neg N1 with ⟨b, hb | hb⟩ <;>
  rcases Int.eq_nat_or_neg N2 with ⟨c, hc | hc⟩ <;>
  rw [ha, hb, hc] <;>
  simp only [Int.neg_tdiv, Int.tdiv_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
    ← Int.natCast_ediv, Int.natCast_tdiv_eq_ediv, ← Int.natCast_mul,
    Nat.div_div_eq_div_mul]

/-! ## Lemmas to validate simplification equality rules over `Int.add`:
  - `x + y = x + z ==> y = z`
  - `x + y = z + x ==> y = z`
  - `y + x = x + z ==> y = z`
  - `y + x = z + x ==> y = z`
  - `N + e = e ==> False (if N ≠ 0)`
  - `x + y = x ==> False (if y ≠ 0)`
  - `N1 = N2 + a ==> N1 - N2 = a`
  - `N1 + a = N2 + b ==> N1 - min(N1, N2) + a = N2 - min(N1, N2) + B`
-/
protected theorem int_add_eq_add_rgt (x y z : Int) : (x + y = x + z) = (y = z) := by
  simp only [Int.add_right_inj]

protected theorem int_add_eq_add_lft (x y z : Int) : (x + y = z + x) = (y = z) := by
  simp only [eq_iff_iff]
  omega

protected theorem int_add_lft_eq_add (x y z: Int) : (y + x = x + z) = (y = z) := by
  simp only [eq_iff_iff]
  omega

protected theorem int_add_lft_eq_add_lft (x y z: Int) : (y + x = z + x) = (y = z) := by
  simp only [Int.add_left_inj]

protected theorem  int_add_left_eq_false (e N : Int) (h : ¬ (0 = N)) : (N + e = e) = False := by
  apply propext
  rw [iff_false]
  omega

protected theorem int_add_right_eq_false (x y : Int) (h : ¬ (0 = y)) : (x + y = x) = False := by
  apply propext
  rw [iff_false]
  omega

protected theorem int_sub_of_eq_add (N1 N2 a M: Int) (h : N1 - N2 = M) :
  (N1 = N2 + a) = (M = a) := by
  subst h
  apply propext
  omega

protected theorem int_add_with_min (N1 N2 a b M1 M2 : Int)
  (h1: N1 - min N1 N2 = M1) (h2 : N2 - min N1 N2 = M2) :
  (N1 + a = N2 + b) = (M1 + a = M2 + b) := by
  subst h1 h2
  apply propext
  omega

/-! ## Lemmas to valiate simplification equality rules over `Int.mul`:
  - `x * y = x * z ==> y = z (if x ≠ 0)`
  - `y * x = z * x ==> y = z (if x ≠ 0)`
  - `x * y = z * x ==> y = z (if x ≠ 0)`
  - `y * x = x * z ==> y = z (if x ≠ 0)`
-/

protected theorem int_mul_eq_mul_rgt (x y z : Int) (h : ¬ (0 = x)) : (x * y = x * z) = (y = z) := by
  apply propext
  have h : x ≠ 0 := Ne.symm h
  exact Int.mul_eq_mul_left_iff h

protected theorem int_mul_lft_eq_mul_lft (x y z : Int) (h : ¬ (0 = x)) : (y * x = z * x) = (y = z) := by
  apply propext
  have h : x ≠ 0 := Ne.symm h
  exact Int.mul_eq_mul_right_iff h

protected theorem int_mul_eq_mul_lft (x y z : Int) (h : ¬ (0 = x)) : (x * y = z * x) = (y = z) := by
  apply propext
  rw [Int.mul_comm]
  have h : x ≠ 0 := Ne.symm h
  exact Int.mul_eq_mul_right_iff h

protected theorem int_mul_lft_eq_mul (x y z : Int) (h : ¬ (0 = x)) : (y * x = x * z) = (y = z) := by
  apply propext
  rw [Int.mul_comm]
  have h : x ≠ 0 := Ne.symm h
  exact Int.mul_eq_mul_left_iff h

/-- Return `Blaster.int_not_lt_of_lt` const expression and cache result. -/
def mkInt_not_lt_of_lt : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.int_not_lt_of_lt)

def mkInt_not_lt_right_of_eq : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.int_not_lt_right_of_eq)

def mkInt_not_lt_left_of_eq : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.int_not_lt_left_of_eq)

def mkInt_not_eq_of_lt_left : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.int_not_eq_of_lt_left)

def mkInt_not_eq_of_lt_right : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.int_not_eq_of_lt_right)

def mkInt_not_zero_eq_of_lt_zero : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.int_not_zero_eq_of_lt_zero)

def mkInt_not_zero_eq_of_zero_lt : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.int_not_zero_eq_of_zero_lt)

def mkInt_sub_min_int_of_eq : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.sub_min_int_of_eq)


end Blaster
