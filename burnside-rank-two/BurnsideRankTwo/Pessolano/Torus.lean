module

/-! Source: Aldo Roberto Pessolano (@PianothShaveck), https://github.com/PianothShaveck/MetabelianBurnsideOrders/blob/5b796565d6fd57460197cf26dd07de9510eb94dc/Torus.lean.
Apache-2.0. The proof is reused with attribution; the module import path is adapted where required. -/
public import BurnsideRankTwo.Pessolano.General
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

@[expose] public section

open OMA.S_mo_485088
namespace Binary
noncomputable section
abbrev A (n : ℕ) := Group.Abelianization (B 2 n)
abbrev P (n : ℕ) : Words 2 →* A n := proj 2 n 1
abbrev x : Words 2 := FreeGroup.of 0
abbrev y : Words 2 := FreeGroup.of 1
abbrev X (n : ℕ) := P n x
abbrev Y (n : ℕ) := P n y
abbrev T (n : ℕ) := ZMod n × ZMod n
variable {n : ℕ}
theorem torsion (a : A n) : a^n = 1 := by
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (commutator (B 2 n)) a
  change (Group.Abelianization.of b)^n = 1
  rw [← map_pow, expB, map_one]

lemma modpow {G : Type} [Group G] {g : G} (h : g^n = 1) (k : ℕ) : g^(k%n) = g^k := by
  calc
    _ = g^(k%n) * (g^n)^(k/n) := by rw [h, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

def coord (n : ℕ) : A n →* Multiplicative (T n) :=
  let t : Words 2 →* Multiplicative (T n) :=
    FreeGroup.lift fun i => Multiplicative.ofAdd (if i = 0 then (1,0) else (0,1))
  Group.Abelianization.lift (QuotientGroup.lift _ t (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w,rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
    change Multiplicative.ofAdd (n • (t w).toAdd) = Multiplicative.ofAdd (0 : T n)
    congr 1
    ext <;> simp [nsmul_eq_mul]))

def xy (a : A n) := (coord n a).toAdd
@[simp] theorem xy_mul (a b : A n) : xy (a*b) = xy a + xy b := by simp [xy]
@[simp] theorem xy_one : xy (1 : A n) = 0 := by simp [xy]
@[simp] theorem xy_X : xy (X n) = (1,0) := by
  change (FreeGroup.lift (fun i : Fin 2 => Multiplicative.ofAdd
    (if i = 0 then ((1,0) : T n) else (0,1))) (FreeGroup.of 0)).toAdd = _
  rw [FreeGroup.lift_apply_of]; rfl
@[simp] theorem xy_Y : xy (Y n) = (0,1) := by
  change (FreeGroup.lift (fun i : Fin 2 => Multiplicative.ofAdd
    (if i = 0 then ((1,0) : T n) else (0,1))) (FreeGroup.of 1)).toAdd = _
  rw [FreeGroup.lift_apply_of]; rfl

def pos (n i j : ℕ) := X n ^ i * Y n ^ j
@[simp] lemma xy_pos (i j : ℕ) : xy (pos n i j) = (↑i,↑j) := by
  have pow (g : A n) (k : ℕ) : xy (g^k) = k • xy g := by simp [xy]
  ext <;> simp [pos,pow,nsmul_eq_mul]

variable [NeZero n]
def back (n : ℕ) [NeZero n] : Multiplicative (T n) →* A n where
  toFun a := pos n a.toAdd.1.val a.toAdd.2.val
  map_one' := by change pos n (0 : ZMod n).val (0 : ZMod n).val = 1; simp [pos]
  map_mul' a b := by
    change pos n (a.toAdd.1 + b.toAdd.1).val (a.toAdd.2 + b.toAdd.2).val = _ * _
    simp only [pos,ZMod.val_add, modpow (torsion _), pow_add]
    ac_rfl

theorem recover (a : A n) : pos n (xy a).1.val (xy a).2.val = a := by
  have he : (back n).comp ((coord n).comp (P n)) = P n := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change pos n (xy (X n)).1.val (xy (X n)).2.val = X n
      simp only [xy_X,pos,ZMod.val_zero,pow_zero,mul_one]
      have val : (1 : ZMod n).val = 1 % n := by simpa using ZMod.val_natCast n 1
      rw [val]
      simpa using modpow (torsion (X n)) 1
    · change pos n (xy (Y n)).1.val (xy (Y n)).2.val = Y n
      simp only [xy_Y,pos,ZMod.val_zero,pow_zero,one_mul]
      have val : (1 : ZMod n).val = 1 % n := by simpa using ZMod.val_natCast n 1
      rw [val]
      simpa using modpow (torsion (Y n)) 1
  have onto : Function.Surjective (P n) :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  obtain ⟨w,rfl⟩ := onto a
  exact DFunLike.congr_fun he w

def grid (n : ℕ) [NeZero n] : A n ≃ T n where
  toFun := xy
  invFun a := pos n a.1.val a.2.val
  left_inv := recover
  right_inv a := by simp
theorem card_A (n : ℕ) [NeZero n] : Nat.card (A n) = n*n := by
  rw [Nat.card_congr (grid n), Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
def secW (a : A n) : Words 2 := x ^ (xy a).1.val * y ^ (xy a).2.val
@[simp] theorem sec_one : secW (1 : A n) = 1 := by simp [secW]
@[simp] theorem sec_proj (a : A n) : P n (secW a) = a := by
  unfold secW
  rw [map_mul,map_pow,map_pow]
  exact recover a

abbrev rel (n : ℕ) [NeZero n] := AddSubgroup.closure (rows (P n) secW n)
theorem metabelian (n : ℕ) [NeZero n] :
    Nat.card (H 2 n 2) = n*n*(rel n).index := by
  exact (OMA.stepOrder 2 n 1 secW sec_one sec_proj).trans
    (congrArg (· * (rel n).index) (card_A n))
#print axioms metabelian
end
end Binary
