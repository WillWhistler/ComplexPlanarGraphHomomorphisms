module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LiftClasses
public import SymPlGH.Decision.ReplicaDatum.OrdinaryLift
public import SymPlGH.Evaluation.Odd.Structure.GaloisHadamard
public import SymPlGH.Evaluation.Ordinary.Record.PhysRecordTables
public import SymPlGH.Decision.Branch.Choice
public import SymPlGH.Decision.Branch.Of
public import SymPlGH.Decision.Compile.Bal.OrdinaryReplica
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# The normal form at the mixed replica

Section 43 (all entries of this palette and of the normalized lift belong to `ℚ(ζ_l)`; the
synchronized replica with its moments), Section 17 (a nonzero odd moment and the reference residue).

* **The odd moment of the replica** (`replica_liftMoment_ne_zero`, `replica_exists_refResidue`): the moment of the
  mixed replica at the constant tuple of a class is the product over the digits of the moments of the lift at the
  degrees `λ_t n` (`liftMoment_tuple`), each nonzero by Galois conjugation since `λ_t` is prime to the order of the
  phases (`liftMoment_mul_ne_zero`, by `sum_pow_coprime_eq`); so a nonzero odd moment of the lift
  (`ordinaryOdd_exists_oddMoment`) gives a reference residue of the replica.
* **The cyclotomic presentation** (`exists_rootPresentation`, `ordinaryLiftCongr`): a matrix of `l`-th roots of
  unity is the image of a matrix over the cyclotomic field `ℚ(ζ_l)`, of degree at most `l`, and a lift carries over
  to it with the same classes, phases, core and scale.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open SymPlGH.Assembly SymPlGH.Evaluation.Parity Polynomial
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.GHStatement
open scoped BigOperators

section Moments

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D)

/-- A moment of a lift as a sum over its class. -/
theorem liftMoment_eq_sum_class (a : Fin Lf.order) (n : ℕ) :
    liftMoment Lf a n = ∑ x : {x // Lf.rowClass x = a}, Lf.rowPhase x.1 ^ n := by
  unfold liftMoment
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) _)

/-- **A moment stays nonzero under a degree prime to the order of the phases** (Galois conjugation, by
`sum_pow_coprime_eq`): if the phases are `C`-th roots of unity and `s` is prime to `C`, a nonzero moment at the degree
`n` is nonzero at the degree `s n`. -/
theorem liftMoment_mul_ne_zero {C : ℕ} (hC : 0 < C) (hph : ∀ x, Lf.rowPhase x ^ C = 1) {s : ℕ} (hs : s.Coprime C)
    {a : Fin Lf.order} {n : ℕ} (ha : liftMoment Lf a n ≠ 0) : liftMoment Lf a (s * n) ≠ 0 := by
  intro h0
  have : NeZero C := ⟨hC.ne'⟩
  set v : (ZMod C)ˣ := (ZMod.unitOfCoprime s hs)⁻¹
  have hcop : (v : ZMod C).val.Coprime C := ZMod.val_coe_unit_coprime v
  have hsv : (s * (v : ZMod C).val) % C = 1 % C := by
    have h1 : ((s * (v : ZMod C).val : ℕ) : ZMod C) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact (ZMod.unitOfCoprime s hs).mul_inv
    rw [← ZMod.natCast_eq_natCast_iff', h1, Nat.cast_one]
  have hmod : ∀ (x : Fin q) (m : ℕ), Lf.rowPhase x ^ m = Lf.rowPhase x ^ (m % C) := fun x m => by
    conv_lhs => rw [← Nat.mod_add_div m C, pow_add, pow_mul, hph, one_pow, mul_one]
  have hexp : ∀ x : Fin q, (Lf.rowPhase x ^ (s * n)) ^ (v : ZMod C).val = Lf.rowPhase x ^ n := fun x => by
    rw [← pow_mul, hmod x (s * n * _), hmod x n]
    congr 1
    rw [show s * n * (v : ZMod C).val = n * (s * (v : ZMod C).val) by ring, Nat.mul_mod, hsv, ← Nat.mul_mod,
      mul_one]
  rw [liftMoment_eq_sum_class] at h0 ha
  have h1 := SymPlGH.Evaluation.Odd.Structure.sum_pow_coprime_eq C hC
    (fun x : {x // Lf.rowClass x = a} => Lf.rowPhase x.1 ^ (s * n))
    (fun x => by rw [← pow_mul, mul_comm, pow_mul, hph, one_pow]) 0 (by rw [h0]; simp) _ hcop
  simp only [hexp] at h1
  exact ha (h1.trans (by simp))

/-- **The phases of a normal lift with entries in `μ_l` are `2l`-th roots of unity** (for
Theorem 43.9): at scale one and
core diagonal one the diagonal entries are the squares of the phases. -/
theorem rowPhase_pow_two_mul (hdiag : ∀ a, Lf.core a a = 1) (h : Lf.scale = 1) {l : ℕ}
    (hroot : ∀ x y, D x y ^ l = 1) (x : Fin q) : Lf.rowPhase x ^ (2 * l) = 1 := by
  have e := Lf.entry x x
  rw [h, ← Lf.class_eq, ← Lf.phase_eq, hdiag, one_mul, mul_one] at e
  rw [pow_mul, sq, ← e, hroot]

end Moments

section Replica

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : OrdinaryLift fun x y => ι (M x y)) (R : Lf.ReplicaDigits)

/-- **A nonzero moment of a lift gives a nonzero moment of its mixed replica at the same degree** (Section 43, the
moments of a tuple class factor, `liftMoment_tuple`): when the phases are `N`-th roots of unity, the moment of the
replica at the constant tuple of a class is the product over the digits of the moments at the degrees `λ_t n`, each
nonzero by Galois conjugation (`liftMoment_mul_ne_zero`). -/
theorem replica_liftMoment_ne_zero (hph : ∀ x, Lf.rowPhase x ^ R.N = 1) {a : Fin Lf.order} {n : ℕ}
    (ha : liftMoment Lf a n ≠ 0) : liftMoment (Lf.replicaMat R) ((Lf.replicaMatDigits R).symm fun _ => a) n ≠ 0 := by
  rw [liftMoment_tuple Lf (Lf.replicaMat R) R.lam (SymPlGH.Decision.ReplicaDatum.msDigits q R.d)
    (Lf.replicaMatDigits R) (Lf.replicaMat_rowClass R) (Lf.replicaMat_rowPhase R)]
  simp only [Equiv.apply_symm_apply]
  exact Finset.prod_ne_zero_iff.mpr fun t _ => liftMoment_mul_ne_zero Lf R.N_pos hph (R.coprime t) ha

/-- **A reference residue of the mixed replica** (for Theorem 43.9): a nonzero odd moment of the lift gives an odd
residue below the period of the replica with a nonzero moment. -/
theorem replica_exists_refResidue (hph : ∀ x, Lf.rowPhase x ^ R.N = 1) (hodd : ∃ a n, Odd n ∧ liftMoment Lf a n ≠ 0) :
    ∃ r₀, Odd r₀ ∧ r₀ < (Lf.replicaMat R).period ∧ ∃ a, liftMoment (Lf.replicaMat R) a r₀ ≠ 0 := by
  obtain ⟨a, n, hn, ha⟩ := hodd
  exact SymPlGH.Evaluation.Ordinary.TypedRecord.exists_refResidue (Lf.replicaMat R)
    ⟨_, n, hn, replica_liftMoment_ne_zero Lf R hph ha⟩

end Replica

/-- **A lift carried to an equal matrix**: the same classes, phases, core and scale. -/
def ordinaryLiftCongr {q : ℕ} {D D' : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) (hD : ∀ x y, D' x y = D x y) :
    OrdinaryLift D' :=
  { Lf with entry := fun x y => by rw [hD, Lf.entry] }

/-- **Roots of unity are presented over the cyclotomic field** (Section 43: all entries of this palette and of the
normalized lift belong to `ℚ(ζ_l)`): a matrix of `l`-th roots of unity is the image of a matrix over a number field of
degree at most `l` under a field embedding. -/
theorem exists_rootPresentation {l : ℕ} (hl : 0 < l) {q : ℕ} (z : Fin q → Fin q → ℂ) (hz : ∀ x y, z x y ^ l = 1) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : K →+* ℂ) (M : Matrix (Fin q) (Fin q) K),
      Module.finrank ℚ K ≤ l ∧ ∀ x y, ι (M x y) = z x y := by
  have : NeZero l := ⟨hl.ne'⟩
  let _ : Algebra ℚ (CyclotomicField l ℚ) := CyclotomicField.algebra l ℚ
  let ι : CyclotomicField l ℚ →+* ℂ := Classical.arbitrary _
  have hζ : IsPrimitiveRoot (ι (IsCyclotomicExtension.zeta l ℚ (CyclotomicField l ℚ))) l :=
    (IsCyclotomicExtension.zeta_spec l ℚ (CyclotomicField l ℚ)).map_of_injective ι.injective
  choose k _ hk using fun x y => hζ.eq_pow_of_pow_eq_one (hz x y)
  refine ⟨CyclotomicField l ℚ, inferInstance, inferInstance, ι,
    fun x y => IsCyclotomicExtension.zeta l ℚ (CyclotomicField l ℚ) ^ k x y, ?_, fun x y => by
      rw [map_pow, hk]⟩
  have h := IsCyclotomicExtension.finrank (n := l) (K := ℚ) (CyclotomicField l ℚ) (cyclotomic.irreducible_rat hl)
  have key : ∀ (i₁ i₂ : Algebra ℚ (CyclotomicField l ℚ)),
      @Module.finrank ℚ (CyclotomicField l ℚ) _ _ i₁.toModule =
        @Module.finrank ℚ (CyclotomicField l ℚ) _ _ i₂.toModule :=
    fun i₁ i₂ => by rw [Subsingleton.elim i₁ i₂]
  exact ((key _ _).trans h).le.trans (Nat.totient_le l)

section Normal

variable {q : ℕ} {P : Presentation q} {c : SheetCode}

/-- **A code of the ordinary odd branch has a nonzero odd moment** at every lift of its denoted matrix (Theorem 17.1,
`ordinary_oddB_iff`). -/
theorem ordinaryOdd_exists_oddMoment (hd : Denotes c (.ordinary P)) (hb : branchOf c = .ordinaryOdd)
    (L₀ : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)) :
    ∃ a n, Odd n ∧ liftMoment L₀ a n ≠ 0 := by
  obtain ⟨-, h⟩ := (branchOf_of_ordinary hd.1).2.mp hb
  have hnv : ¬ OddMomentsVanish L₀ := fun hv => by
    rw [← ordinary_oddB_iff hd L₀] at hv
    simp [h] at hv
  unfold OddMomentsVanish at hnv
  push Not at hnv
  obtain ⟨a, n, hn, ha⟩ := hnv
  exact ⟨a, n, hn, ha⟩

end Normal

end SymPlGH.Decision.Compile.Bal.OrdPal
