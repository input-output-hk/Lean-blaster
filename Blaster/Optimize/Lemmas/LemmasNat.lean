import Lean
import Blaster.Optimize.Env

open Lean Meta Blaster.Optimize

namespace Blaster

/-! ## Lemmas validating the normalization and simplifications rules on `Nat` -/

/-! Lemma to validate simplification rule `(N1 + n) - N2 ==> (N1 "-" N2) + n (if N1 ≥ N2)`. -/
protected theorem nat_add_sub_assoc : ∀ (x y z : Nat), x ≥ z → (x + y) - z = (x - z) + y := by
 intros x y z h1; simp at *
 have h2 := Nat.add_sub_assoc h1 y
 rw [Nat.add_comm x y]
 rw [h2]
 rw [Nat.add_comm (x - z) y]

protected theorem nat_not_lt_of_lt {a b : Nat} (h : a < b) : ¬ b < a := by
  apply (Nat.lt_asymm h)

protected theorem nat_not_lt_right_of_eq {a b : Nat} (h : a = b) : ¬ b < a := by
  apply (Nat.not_lt_of_le (Nat.le_of_eq h))

protected theorem nat_not_lt_left_of_eq {a b : Nat} (h : a = b) : ¬ a < b := by
  apply (Nat.not_lt_of_le (Nat.le_of_eq (eq_comm.1 h)))

protected theorem nat_not_eq_of_lt_left {a b : Nat} (h : a < b) : ¬ a = b := by
  unfold Not; intro h1; have h2 := Blaster.nat_not_lt_left_of_eq h1; contradiction

protected theorem nat_not_eq_of_lt_right {a b : Nat} (h : b < a) : ¬ a = b := by
  unfold Not; intro h1; have h2 := Blaster.nat_not_lt_right_of_eq h1; contradiction

protected theorem nat_not_zero_eq_of_zero_lt {a : Nat} (h : 0 < a) : ¬ 0 = a := by
  unfold Not; intro h1; rw [h1] at h; simp at *

protected theorem nat_zero_lt_of_not_zero_eq {a : Nat} (h : ¬ 0 = a) : 0 < a := by grind

protected theorem sub_min_nat_of_eq (N1 N2 a b : Nat) (h : N1 + a = N2 + b) :
    N1 - Nat.min N1 N2 + a = N2 - Nat.min N1 N2 + b := by
    by_cases h : N1 ≤ N2 <;> simp [Nat.min_def, h] <;> omega

/-! Lemma to validate simplification rule `e < 0 ==> False (if Type(e) = Nat)`. -/
protected theorem nat_lt_zero_eq_false (a : Nat) : (a < 0) = False :=
  propext ⟨fun h => Nat.not_lt_zero a h, fun h => h.elim⟩

/-! Lemma to validate normalization rule `e1 ≤ e2 ==> ¬ (e2 < e1) (if Type(e1) = Nat)`. -/
protected theorem nat_le_eq_not_lt (a b : Nat) : (a ≤ b) = (¬ (b < a)) :=
  propext ⟨fun h hlt => Nat.lt_irrefl b (Nat.lt_of_lt_of_le hlt h),
           Nat.le_of_not_lt⟩

/-! Lemma to validate normalization rule `Nat.le ==> ≤`. -/
protected theorem nat_le_eq_le : Nat.le = (LE.le : Nat → Nat → Prop) := rfl

/-! Lemma to validate normalization rule `LE.le ==> λ x y => ¬ (y < x) (if Type(x) = Nat)`. -/
protected theorem nat_le_fun_eq : (LE.le : Nat → Nat → Prop) = fun x y => ¬ (y < x) :=
  funext fun a => funext fun b => Blaster.nat_le_eq_not_lt a b

/-! Lemma to validate normalization rule `¬ (0 < e) ==> 0 = e (if Type(e) = Nat)`. -/
protected theorem nat_not_zero_lt_eq_zero_eq (a : Nat) : (¬ (0 < a)) = (0 = a) :=
  propext (by omega)

/-! Lemma to validate simplification rule `(N1 + n) - N2 ==> (N1 "-" N2) + n (if N1 ≥ N2)`. -/
protected theorem nat_add_sub_of_ble {c a : Nat} (b : Nat) (h : Nat.ble c a = true) :
    (a + b) - c = (a - c) + b :=
  Nat.sub_add_comm (Nat.le_of_ble_eq_true h)

/-! Lemma to validate simplification rule
    `(N1 * n) / N2 ==> ((N1 / g) * n) / (N2 / g)` (with `g = gcd N1 N2`). -/
protected theorem nat_mul_div_cancel_gcd {a b g : Nat} (x : Nat)
    (hg : Nat.ble 1 g = true)
    (ha : Nat.beq (a % g) 0 = true)
    (hb : Nat.beq (b % g) 0 = true) :
    (a * x) / b = ((a / g) * x) / (b / g) := by
  have hg' : 0 < g := Nat.le_of_ble_eq_true hg
  have ha' : a % g = 0 := Nat.eq_of_beq_eq_true ha
  have hb' : b % g = 0 := Nat.eq_of_beq_eq_true hb
  have hag : a = a / g * g := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha')).symm
  have hbg : b = b / g * g := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hb')).symm
  have key : a / g * g * x / (b / g * g) = a / g * x / (b / g) := by
    rw [Nat.mul_assoc, Nat.mul_comm g x, ← Nat.mul_assoc]
    exact Nat.mul_div_mul_right _ _ hg'
  rw [← hag, ← hbg] at key
  exact key

/-! Lemma to validate simplification rule `n * n^m ===> n ^ (m + 1)`. -/
protected theorem nat_mul_pow_eq (a m : Nat) : a * a ^ m = a ^ (1 + m) := by
  rw [Nat.add_comm]; exact Nat.pow_succ'.symm

/-! Helper turning `¬ (0 = n)` into `0 < n`. -/
protected theorem nat_pos_of_ne_zero {n : Nat} (h : ¬ (0 = n)) : 0 < n := by omega

/-! Lemma to validate simplification rule `(a * n) % b ==> 0 (if a % b = 0)`. -/
protected theorem nat_mul_mod_of_mod_eq_zero {a b : Nat} (x : Nat)
    (h : Nat.beq (a % b) 0 = true) : (a * x) % b = 0 := by
  have h' : a % b = 0 := Nat.eq_of_beq_eq_true h
  rw [Nat.mul_mod, h', Nat.zero_mul, Nat.zero_mod]

/-! Lemma to validate simplification rule
    `List.length (e₁ :: ... :: eₙ :: x) ==> n + List.length x`, `h` holding by `rfl`. -/
protected theorem list_length_cons_eq {α : Type u} (l x : List α) (n : Nat)
    (h : l.length = x.length + n) : l.length = Nat.add n x.length :=
  h.trans (Nat.add_comm _ _)

/-! ## Lemmas validating the `optimizeLT` simplification and normalization rules on `Nat` -/

/-! Lemma to validate simplification rule `e < e ==> False`. -/
protected theorem nat_lt_self_eq_false (a : Nat) : (a < a) = False :=
  propext ⟨fun h => by omega, False.elim⟩

/-! Lemma to validate constant fold `N1 < N2 ==> True (if N1 "<" N2)`. -/
protected theorem nat_lt_eq_true (a b : Nat) (h : decide (a < b) = true) : (a < b) = True :=
  eq_true (of_decide_eq_true h)

/-! Lemma to validate constant fold `N1 < N2 ==> False (if ¬ (N1 "<" N2))`. -/
protected theorem nat_lt_eq_false (a b : Nat) (h : decide (a < b) = false) : (a < b) = False :=
  eq_false (of_decide_eq_false h)

/-! Lemma to validate simplification rule `e < 1 ==> 0 = e`. -/
protected theorem nat_lt_one_eq_zero_eq (a : Nat) : (a < 1) = (0 = a) :=
  propext (by omega)

/-! Lemma to validate simplification rule `a + b < a ==> False`. -/
protected theorem nat_add_lt_self_eq_false (a b : Nat) : (a + b < a) = False :=
  propext ⟨fun h => by omega, False.elim⟩

/-! Lemma to validate simplification rule `b + a < a ==> False`. -/
protected theorem nat_add_lt_self_right_eq_false (a b : Nat) : (b + a < a) = False :=
  propext ⟨fun h => by omega, False.elim⟩

/-! Lemma to validate simplification rule `e < N + e ==> True (if N > 0)`. -/
protected theorem nat_lt_add_left_eq_true (a n : Nat) (h : Nat.ble 1 n = true) :
    (a < n + a) = True := by
  have h1 : 1 ≤ n := Nat.le_of_ble_eq_true h
  exact propext ⟨fun _ => trivial, fun _ => by omega⟩

/-! Lemma to validate simplification rule `N1 + a < N2 ==> False (if N2 ≤ N1)`. -/
protected theorem nat_add_const_lt_eq_false (a n1 n2 : Nat) (h : Nat.ble n2 n1 = true) :
    (n1 + a < n2) = False := by
  have : n2 ≤ n1 := Nat.le_of_ble_eq_true h
  exact propext ⟨fun h => by omega, False.elim⟩

/-! Lemma to validate simplification rule `N1 + a < N2 ==> a < N2 "-" N1`. -/
protected theorem nat_add_const_lt_eq_lt_sub (a n1 n2 : Nat) :
    (n1 + a < n2) = (a < n2 - n1) := propext (by omega)

/-! Lemma to validate simplification rule `N1 < N2 + a ==> True (if N1 < N2)`. -/
protected theorem nat_const_lt_add_eq_true (a n1 n2 : Nat) (h : Nat.blt n1 n2 = true) :
    (n1 < n2 + a) = True := by
  have h1 : n1 < n2 := cast Nat.blt_eq h
  exact propext ⟨fun _ => trivial, fun _ => by omega⟩

/-! Lemma to validate simplification rule `N1 < N2 + a ==> N1 "-" N2 < a (if N1 ≥ N2)`. -/
protected theorem nat_const_lt_add_eq_sub_lt (a n1 n2 : Nat) (h : Nat.ble n2 n1 = true) :
    (n1 < n2 + a) = (n1 - n2 < a) := by
  have : n2 ≤ n1 := Nat.le_of_ble_eq_true h
  exact propext (by omega)

/-! Lemma to validate simplification rule
    `N1 + a < N2 + b ==> N1 "-" min(N1, N2) + a < N2 "-" min(N1, N2) + b`.
    `m1` and `m2` are the (already reduced) constants `N1 "-" min(N1, N2)` and
    `N2 "-" min(N1, N2)`, so the reconstructed goal matches the optimizer output literally. -/
protected theorem nat_add_both_lt (a b n1 n2 m1 m2 : Nat)
    (h1 : n1 - min n1 n2 = m1) (h2 : n2 - min n1 n2 = m2) :
    (n1 + a < n2 + b) = (m1 + a < m2 + b) := by
  subst h1 h2; exact propext (by omega)

/-! Lemma to validate normalization rule `a < 1 + b ==> ¬ (b < a)`. -/
protected theorem nat_lt_one_add_eq_not_lt (a b : Nat) : (a < 1 + b) = (¬ (b < a)) :=
  propext (by omega)

/-! Lemmas to validate simplification rule `0 < x + y ==> True (if x ≠ 0 ∨ y ≠ 0)`. -/
protected theorem nat_zero_lt_add_of_ne_fst (a b : Nat) (h : ¬ (0 = a)) :
    (0 < a + b) = True := eq_true (by omega)

protected theorem nat_zero_lt_add_of_ne_snd (a b : Nat) (h : ¬ (0 = b)) :
    (0 < a + b) = True := eq_true (by omega)

/-! ## Lemmas validating the hypothesis-context `optimizeLT` reductions on `Nat`. -/

/-! Lemma to validate simplification rule `a < a + b ==> False (if 0 = b)`. -/
protected theorem nat_lt_add_self_eq_false_of_zero_eq (a b : Nat) (h : 0 = b) :
    (a < a + b) = False := propext ⟨fun hlt => by omega, False.elim⟩

/-! Lemma to validate simplification rule `a < b + a ==> False (if 0 = b)`. -/
protected theorem nat_lt_add_self_right_eq_false_of_zero_eq (a b : Nat) (h : 0 = b) :
    (a < b + a) = False := propext ⟨fun hlt => by omega, False.elim⟩

/-! Lemma to validate simplification rule `a < a + b ==> True (if 0 < b)`. -/
protected theorem nat_lt_add_self_eq_true_of_zero_lt (a b : Nat) (h : 0 < b) :
    (a < a + b) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩

/-! Lemma to validate simplification rule `a < b + a ==> True (if 0 < b)`. -/
protected theorem nat_lt_add_self_right_eq_true_of_zero_lt (a b : Nat) (h : 0 < b) :
    (a < b + a) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩

/-! Lemma to validate simplification rule `N < e ==> False (if ¬ (N - 1 < e))`. -/
protected theorem nat_lt_false_of_not_pred_lt (n e : Nat) (h : ¬ (n - 1 < e)) :
    (n < e) = False := propext ⟨fun hlt => by omega, False.elim⟩

/-- Validates the normalization `Nat.ble x y ==> Blaster.decide' (x ≤ y)`. -/
protected theorem nat_ble_eq_decide' (x y : Nat) : Nat.ble x y = Blaster.decide' (x ≤ y) := by
  cases h : Nat.ble x y
  · have hn : ¬ (x ≤ y) := by rw [← Nat.ble_eq, h]; exact Bool.false_ne_true
    exact ((Blaster.decide'_false (x ≤ y)).mpr hn).symm
  · have hp : x ≤ y := by rw [← Nat.ble_eq]; exact h
    exact ((Blaster.decide'_true (x ≤ y)).mpr hp).symm

/-! Point-free forms of the normalizations `Nat.succ x ==> 1 + x`, `Nat.pred x ==> x - 1` and
  `Nat.ble x y ==> Blaster.decide' (¬ y < x)`, whose step rewrites the head whatever its operands
  are or become (see `pushOpaqueFunProofStep`). -/

protected theorem nat_succ_equiv : Nat.succ = fun n => 1 + n := funext Nat.succ_eq_one_add

protected theorem nat_pred_equiv : Nat.pred = fun n => n - 1 := funext fun _ => Nat.pred_eq_sub_one

protected theorem nat_ble_equiv : Nat.ble = fun x y => Blaster.decide' (¬ y < x) :=
  funext fun x => funext fun y =>
    (Blaster.nat_ble_eq_decide' x y).trans (congrArg Blaster.decide' (Blaster.nat_le_eq_not_lt x y))

/-! ## Lemmas for validating the hypothesis-context `OptimizeEq` reductions on `Nat`:
  - `0 = x * y ==> False (if x ≠ 0 ∧ y ≠ 0)` -/

protected theorem nat_mul_eq_false_of_ne (a b : Nat) (h1: ¬ (0 = a)) (h2 : ¬ (0 = b)) :
  (0 = a * b) = False := by
  apply propext
  rw [iff_false, ← ne_eq]
  have h1 : a ≠ 0 := Ne.symm h1
  have h2 : b ≠ 0 := Ne.symm h2
  exact (Nat.mul_ne_zero h1 h2).symm

protected theorem nat_add_eq_false_of_ne_fst (a b : Nat) (h : ¬ (0 = a)) :
  (0 = a + b) = False := by
  apply propext
  rw [iff_false, ← ne_eq]
  omega

protected theorem nat_add_eq_false_of_ne_snd (a b : Nat) (h : ¬ (0 = b)) :
  (0 = a + b) = False := by
  apply propext
  rw [iff_false, ← ne_eq]
  omega

/-! ## Lemmas to validate simplification equality rules over `Nat.add`:
  - `x + y = x + z ==> y = z`
  - `x + y = z + x ==> y = z`
  - `y + x = x + z ==> y = z`
  - `y + x = z + x ==> y = z`
  - `e = N + e ==> False (if N ≠ 0)`
  - `x + y = x ==> False (if y ≠ 0)`
  - `N2 = N1 + a ==> False (if N2 < N1)`
  - `N1 = N2 + a ==> N1 - N2 = a (if N1 ≥ N2)`
  - `N1 + a = N2 + b ==> N1 - min(N1, N2) + a = N2 - min(N1, N2) + b`
-/

protected theorem nat_add_eq_add_rgt (x y z : Nat) : (x + y = x + z) = (y = z) := by
  simp only [Nat.add_left_cancel_iff]

protected theorem nat_add_eq_add_lft (x y z : Nat) : (x + y = z + x) = (y = z) := by
  simp only [Nat.add_comm, Nat.add_left_cancel_iff]

protected theorem nat_add_lft_eq_add (x y z: Nat) : (y + x = x + z) = (y = z) := by
  simp only [Nat.add_comm, Nat.add_left_cancel_iff]

protected theorem nat_add_lft_eq_add_lft (x y z: Nat): (y + x = z + x) = (y = z) := by
  simp only [Nat.add_comm, Nat.add_left_cancel_iff]

protected theorem nat_add_left_eq_false (e N : Nat) (h : ¬ (0 = N)) : (N + e = e) = False := by
  apply propext
  rw [iff_false]
  omega

protected theorem nat_add_right_eq_false (a b : Nat) (h : ¬ (0 = b)) : (a + b = a) = False := by
  apply propext
  rw [iff_false]
  omega

protected theorem nat_eq_add_false_if_lt (N1 N2 a : Nat) (h : N2 < N1) : (N2 = N1 + a) = False := by
  apply propext
  rw [iff_false]
  omega

protected theorem nat_sub_eq_from_ge_add (N1 N2 a : Nat) (h : N1 ≥ N2): (N1 = N2 + a) = (N1 - N2 = a) := by
  apply propext
  exact Iff.symm (Nat.sub_eq_iff_eq_add' h)

protected theorem nat_add_with_min (N1 N2 a b M1 M2 : Nat)
    (h1 : N1 - min N1 N2 = M1) (h2 : N2 - min N1 N2 = M2) :
    (N1 + a = N2 + b) = (M1 + a = M2 + b) := by
  subst h1 h2
  apply propext
  omega

/-! ## Lemmas to validate simplification equality rules over `Nat.mul`:
    - `x * y = x * z ==> y = z (if x ≠ 0)`
    - `x * y = z * x ==> y = z (if x ≠ 0)`
    - `y * x = x * z ==> y = z (if x ≠ 0)`
    - `y * x = z * x ==> y = z (if x ≠ 0)`
-/

protected theorem nat_mul_eq_mul_rgt (x y z : Nat) (h : ¬ (0 = x)) : (x * y = x * z) = (y = z) := by
  apply propext
  have h : x ≠ 0 := Ne.symm h
  rw [Nat.mul_right_inj h]

protected theorem nat_mul_eq_mul_lft (x y z : Nat) (h : ¬ (0 = x)) : (x * y = z * x) = (y = z) := by
  apply propext
  have h : x ≠ 0 := Ne.symm h
  rw [Nat.mul_comm, Nat.mul_left_inj h]

protected theorem nat_mul_lft_eq_mul (x y z : Nat) (h : ¬ (0 = x)) : (y * x = x * z) = (y = z) := by
  apply propext
  have h : x ≠ 0 := Ne.symm h
  rw [Nat.mul_comm, Nat.mul_right_inj h]

protected theorem nat_mul_lft_eq_mul_lft (x y z : Nat) (h : ¬ (0 = x)) : (y * x = z * x) = (y = z) := by
  apply propext
  have h : x ≠ 0 := Ne.symm h
  rw [Nat.mul_left_inj h]

/-- Return `Blaster.nat_not_lt_of_lt` const expression and cache result. -/
def mkNat_not_lt_of_lt : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.nat_not_lt_of_lt)

def mkNat_not_lt_right_of_eq : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.nat_not_lt_right_of_eq)

def mkNat_not_lt_left_of_eq : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.nat_not_lt_left_of_eq)

def mkNat_not_eq_of_lt_left : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.nat_not_eq_of_lt_left)

def mkNat_not_eq_of_lt_right : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.nat_not_eq_of_lt_right)

def mkNat_not_zero_eq_of_zero_lt : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.nat_not_zero_eq_of_zero_lt)

def mkNat_zero_lt_of_not_zero_eq : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.nat_zero_lt_of_not_zero_eq)

def mkNat_sub_min_nat_of_eq : TranslateEnvT Expr := mkExpr (mkConst ``Blaster.sub_min_nat_of_eq)

end Blaster
