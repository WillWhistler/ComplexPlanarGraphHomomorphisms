module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotLabelled

/-!
# The modulus property of the rest spinor of a block

Theorem 15.22.

The rest spinor `χ` of a block has the modulus property for every graded product, over the
positions of the rest, of elements of the slot group bases (`rest_modulus`). On a labelled slot
such an element is a labelled group element times a monomial in the odd generators of the queer
factors of the site. The labelled parts carry the labelled claim of the block over (the tail
action of `labelled_one`); the monomials in the odd generators either fix `χ` up to a phase, when
they contain both generators of every queer pair they meet, or make the expectation vanish
(`clifford_phase`, `clifford_zero`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open Algebra.Super (IsHom)
open LabelledProd (prod_isHom)
open scoped ComplexOrder

section Generic

variable {r : Type} [Fintype r] [DecidableEq r]

set_option backward.proofsInPublic true in
/-- Signs have norm one. -/
theorem norm_sgn (e : ZMod 2) : ‖Algebra.Super.sgn e‖ = 1 := by
  rcases Algebra.Super.zmod2_cases e with rfl | rfl
  · rw [Algebra.Super.sgn_zero]; simp
  · rw [Algebra.Super.sgn_one]; simp

set_option backward.proofsInPublic true in
/-- A product of matrices each supercommuting with `y` supercommutes with `y` with the summed sign. -/
theorem prod_mul_comm_sgn : ∀ (m : ℕ) (x : Fin m → Matrix r r ℂ) (y : Matrix r r ℂ)
    (d : Fin m → ZMod 2), (∀ i, x i * y = Algebra.Super.sgn (d i) • (y * x i)) →
    (List.ofFn x).prod * y = Algebra.Super.sgn (∑ i, d i) • (y * (List.ofFn x).prod)
  | 0, x, y, d, _ => by simp [Algebra.Super.sgn_zero]
  | m + 1, x, y, d, h => by
    have ih := prod_mul_comm_sgn m (fun i => x i.succ) y (fun i => d i.succ) (fun i => h i.succ)
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc,
      h 0, Matrix.smul_mul, smul_smul, Fin.sum_univ_succ, Algebra.Super.sgn_add, Matrix.mul_assoc,
      mul_comm (Algebra.Super.sgn (∑ i : Fin m, d i.succ))]

set_option backward.proofsInPublic true in
omit [DecidableEq r] in
/-- An odd operator has zero expectation in a vector supported on one parity. -/
theorem dot_odd_zero {par : r → ZMod 2} {Y : Matrix r r ℂ} (hY : IsHom par 1 Y) {v : r → ℂ}
    (hv : ∀ a b, v a ≠ 0 → v b ≠ 0 → par a = par b) : star v ⬝ᵥ (Y *ᵥ v) = 0 := by
  unfold dotProduct
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : v a = 0
  · simp [ha]
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : v b = 0
  · simp [hb]
  have hYab : Y a b = 0 := by
    by_contra h
    have h1 := hY a b h
    rw [hv a b ha hb] at h1
    rcases Algebra.Super.zmod2_cases (par b) with e | e <;> rw [e] at h1 <;> exact absurd h1 (by decide)
  simp [hYab]

set_option backward.proofsInPublic true in
/-- The product over the selected elements equals the product with the others replaced by the
    identity. -/
theorem filter_map_prod {A : Type} (Cm : A → Matrix r r ℂ) (sel : A → Bool) : ∀ l : List A,
    ((l.filter sel).map Cm).prod = (l.map fun a => if sel a then Cm a else 1).prod
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons]
    by_cases h : sel a <;> simp [h, filter_map_prod Cm sel l]

end Generic

section Words

variable {S : SiteAlphabet}

set_option backward.proofsInPublic true in
/-- The natural-number reading of a homogeneous site matrix is homogeneous. -/
theorem slotHom_natMat {f : Fin S.types} {d : ZMod 2} {X : SiteMat S f}
    (hX : IsHom (sitePar S f) d X) : SlotHom f d (natMat X) := fun a b hab => by
  simp only [natMat, a.isLt, b.isLt, and_self, ↓reduceDIte] at hab
  exact hX a b hab

set_option backward.proofsInPublic true in
/-- Embeddings of homogeneous operators at different positions supercommute. -/
theorem Erg_comm {u : List (Fin S.types)} {p p' : Fin u.length} (hpp : p.val ≠ p'.val)
    {f f' : Fin S.types} (h : u[p] = f) (h' : u[p'] = f') {d d' : ZMod 2} {X : SiteMat S f}
    {X' : SiteMat S f'} (hX : IsHom (sitePar S f) d X) (hX' : IsHom (sitePar S f') d' X') :
    Erg u p f X * Erg u p' f' X' = Algebra.Super.sgn (d * d') • (Erg u p' f' X' * Erg u p f X) := by
  subst h h'
  rw [Erg_hom rfl hX, Erg_hom rfl hX']
  exact embedH_comm u p p' p.isLt p'.isLt hpp (slotHom_natMat hX) (slotHom_natMat hX')

end Words

variable {S : SiteAlphabet} {L : ExactFieldPresentation} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t} (Z : SiteSplit C F)
  (w : List (Fin S.types)) {partner : Slot F w → Slot F w}
  (hpart : PartnerInvolution partner)

set_option backward.proofsInPublic true in
/-- The queer unlabelled slots of a block. -/
abbrev QS : Type := {s : Slot F w // Unlab (F w[s.1]) s.2 ∧ Z.queer w[s.1] s.2 = true}

set_option backward.proofsInPublic true in
noncomputable instance : DecidableEq (QS Z w) := Classical.decEq _

set_option backward.proofsInPublic true in
/-- A queer factor of the site at `q`, as a queer slot of the block. -/
def mkQ (q : Fin w.length) (i : QF Z w[q]) : QS Z w := ⟨⟨q, i.1⟩, i.2⟩

set_option backward.proofsInPublic true in
/-- The queer slots of a block, site by site, in the order of the monomials `cmono`. -/
def qList : List (QS Z w) :=
  (List.ofFn fun q : Fin w.length => List.ofFn fun k : Fin (Fintype.card (QF Z w[q])) =>
    mkQ Z w q ((Fintype.equivFin (QF Z w[q])).symm k)).flatten

set_option backward.proofsInPublic true in
/-- The queer slots whose odd generator occurs in the monomials with exponents `b`. -/
def qSel (b : ∀ q : Fin w.length, QF Z w[q] → ZMod 2) (a : QS Z w) : Bool :=
  decide (b a.1.1 ⟨a.1.2, a.2⟩ = 1)

set_option backward.proofsInPublic true in
/-- The pairs of a block have equal queerness. -/
def QueerEq (partner : Slot F w → Slot F w) : Prop :=
  ∀ m : Fin (firsts Z w partner).length,
    Z.queer w[(firsts Z w partner)[m].1] (firsts Z w partner)[m].2 =
      Z.queer w[(partner (firsts Z w partner)[m]).1] (partner (firsts Z w partner)[m]).2

set_option backward.proofsInPublic true in
/-- The list of queer slots is duplicate-free. -/
theorem qList_nodup : (qList Z w).Nodup := by
  unfold qList
  rw [List.nodup_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hl
    rw [List.nodup_ofFn]
    intro k k' e
    have h1 := congrArg (fun a : QS Z w => a.1) e
    simp only [mkQ] at h1
    have h2 := eq_of_heq (Sigma.mk.inj h1).2
    exact (Fintype.equivFin _).symm.injective (Subtype.ext h2)
  · rw [List.pairwise_ofFn]
    intro i j hij
    rw [List.disjoint_left]
    intro a ha hb
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨k', e⟩ := List.mem_ofFn.mp hb
    have h1 := congrArg (fun a : QS Z w => a.1.1) e
    simp only [mkQ] at h1
    exact absurd h1 (ne_of_gt hij)

include hpart

set_option backward.proofsInPublic true in
/-- The rest word at the position of `q` is the rest factor type of site `q`. -/
theorem rtyp (q : Fin w.length) :
    (rword Z w partner)[(⟨q.val, rword_lt Z w hpart q⟩ : Fin (rword Z w partner).length)] =
      Z.factor w[q] Z.rslot :=
  rword_getElem Z w hpart q

set_option backward.proofsInPublic true in
/-- Every unlabelled slot is the first or the second slot of some pair. -/
theorem first_or_second (s : Slot F w) (hs : Unlab (F w[s.1]) s.2) :
    ∃ m : Fin (firsts Z w partner).length,
      (firsts Z w partner)[m] = s ∨ (firsts Z w partner)[m] = partner s := by
  by_cases h : s ∈ firsts Z w partner
  · obtain ⟨m, hm, e⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨m, hm⟩, Or.inl e⟩
  · have hp := hpart s hs
    have hne : bpos Z w s ≠ bpos Z w (partner s) := fun e =>
      hp.2.1 (bpos_injective Z w hs hp.1 e).symm
    rw [mem_firsts] at h
    push Not at h
    have hlt : bpos Z w (partner s) < bpos Z w s := lt_of_le_of_ne (h hs) (fun e => hne e.symm)
    have h2 : partner s ∈ firsts Z w partner := by
      rw [mem_firsts]; exact ⟨hp.1, by rw [hp.2.2]; exact hlt⟩
    obtain ⟨m, hm, e⟩ := List.mem_iff_getElem.mp h2
    exact ⟨⟨m, hm⟩, Or.inr e⟩

set_option backward.proofsInPublic true in
/-- A slot and its partner have the same queer flag. -/
theorem queer_partner (hqe : QueerEq Z w partner) (s : Slot F w) (hs : Unlab (F w[s.1]) s.2) :
    Z.queer w[(partner s).1] (partner s).2 = Z.queer w[s.1] s.2 := by
  let qf : Slot F w → Bool := fun s => Z.queer w[s.1] s.2
  obtain ⟨m, e | e⟩ := first_or_second Z w hpart s hs
  · have h1 : qf (firsts Z w partner)[m] = qf (partner (firsts Z w partner)[m]) := hqe m
    rw [e] at h1; exact h1.symm
  · have h1 : qf (firsts Z w partner)[m] = qf (partner (firsts Z w partner)[m]) := hqe m
    rw [e, (hpart s hs).2.2] at h1; exact h1

set_option backward.proofsInPublic true in
/-- The partner of a queer slot. -/
def qpa (hqe : QueerEq Z w partner) (a : QS Z w) : QS Z w :=
  ⟨partner a.1, (hpart a.1 a.2.1).1, by rw [queer_partner Z w hpart hqe a.1 a.2.1]; exact a.2.2⟩

set_option backward.proofsInPublic true in
/-- The odd generator of a queer slot, on the rest of the reordered word. -/
def QC (a : QS Z w) :
    Matrix (SpinIdx Z.S' (rword Z w partner)) (SpinIdx Z.S' (rword Z w partner)) ℂ :=
  Erg (rword Z w partner) ⟨a.1.1.val, rword_lt Z w hpart a.1.1⟩ (Z.factor w[a.1.1] Z.rslot)
    (oddC Z w[a.1.1] a.1.2)

set_option backward.proofsInPublic true in
/-- The Clifford generator at a queer slot is the odd graded embedding of its odd generator. -/
theorem QC_eq (a : QS Z w) :
    QC Z w hpart a = embedH (rword Z w partner) a.1.1.val 1 (Z.odd w[a.1.1] a.1.2) := by
  unfold QC
  rw [Erg_hom (rtyp Z w hpart a.1.1) (oddC_isHom Z w[a.1.1] a.1.2)]
  apply embedH_congr _ _ (rword_lt Z w hpart a.1.1)
  rw [rword_getElem Z w hpart a.1.1, sm_natMat]
  rfl

set_option backward.proofsInPublic true in
/-- Each Clifford generator at a queer slot is an odd generator on the rest word. -/
theorem oddGen_QC (hn : ∀ q : Fin w.length, 0 < S.spin w[q]) (a : QS Z w) :
    OddGen (rword Z w partner) (a.1.1.val, Z.odd w[a.1.1] a.1.2) :=
  (oddGen_iff (rword_getElem? Z w hpart a.1.1)).mpr
    ⟨fun x y h => Z.odd_odd w[a.1.1] a.1.2 x y h, oddC_sq Z w[a.1.1] (hn a.1.1) a.2⟩

set_option backward.proofsInPublic true in
/-- The Clifford generators of the queer slots form a Clifford family. -/
theorem clifford_family (hn : ∀ q : Fin w.length, 0 < S.spin w[q]) (hqe : QueerEq Z w partner) :
    CliffordFamily (QC Z w hpart) (qpa Z w hpart hqe) where
  sq a := by
    unfold QC
    rw [← Erg_mul (rtyp Z w hpart a.1.1), oddC_sq Z w[a.1.1] (hn a.1.1) a.2,
      Erg_one (rtyp Z w hpart a.1.1)]
  anti a c hac := by
    rw [QC_eq, QC_eq]
    have h := embedH_anticomm (oddGen_QC Z w hpart hn a) (oddGen_QC Z w hpart hn c)
      (antiGen_slots Z w hn a.1 c.1 a.2 c.2 (fun e => hac (Subtype.ext e))
        (rword_getElem? Z w hpart a.1.1))
    exact h
  herm a := by
    unfold QC
    rw [Erg_conjTranspose (rtyp Z w hpart a.1.1), oddC_herm Z w[a.1.1] (hn a.1.1) a.2]
  invol a := Subtype.ext (hpart a.1 a.2.1).2.2
  nofix a := fun e => (hpart a.1 a.2.1).2.1 (congrArg Subtype.val e)

set_option backward.proofsInPublic true in
/-- Under the pair eigenvector hypotheses, the rest spinor has the modulus property for the paired
    Clifford products. -/
theorem qJ (hn : ∀ q : Fin w.length, 0 < S.spin w[q]) (hqe : QueerEq Z w partner)
    {χ : SpinIdx Z.S' (rword Z w partner) → ℂ}
    (hJ : ∀ (m : Fin (firsts Z w partner).length) (c c' : Gen), pairCs Z w partner m = [c, c'] →
      ∃ μ : ℂ, μ * μ = 1 ∧
        (Complex.I • (embedH (rword Z w partner) c.1 1 c.2 *
          embedH (rword Z w partner) c'.1 1 c'.2)) *ᵥ χ = μ • χ)
    (a : QS Z w) :
    ∃ μ : ℂ, μ * μ = 1 ∧
      (Complex.I • (QC Z w hpart a * QC Z w hpart (qpa Z w hpart hqe a))) *ᵥ χ = μ • χ := by
  have hqa : Z.queer w[(partner a.1).1] (partner a.1).2 = true := (qpa Z w hpart hqe a).2.2
  obtain ⟨m, e | e⟩ := first_or_second Z w hpart a.1 a.2.1
  · have hc : pairCs Z w partner m = [(a.1.1.val, Z.odd w[a.1.1] a.1.2),
        ((partner a.1).1.val, Z.odd w[(partner a.1).1] (partner a.1).2)] := by
      unfold pairCs
      rw [e, Cg_eq Z w a.1 a.2.2, Cg_eq Z w (partner a.1) hqa]
      rfl
    obtain ⟨μ, hμ, hJm⟩ := hJ m _ _ hc
    refine ⟨μ, hμ, ?_⟩
    rw [QC_eq Z w hpart a, QC_eq Z w hpart (qpa Z w hpart hqe a)]
    exact hJm
  · have hc : pairCs Z w partner m = [((partner a.1).1.val, Z.odd w[(partner a.1).1] (partner a.1).2),
        (a.1.1.val, Z.odd w[a.1.1] a.1.2)] := by
      unfold pairCs
      rw [e, (hpart a.1 a.2.1).2.2, Cg_eq Z w (partner a.1) hqa, Cg_eq Z w a.1 a.2.2]
      rfl
    obtain ⟨μ, hμ, hJm⟩ := hJ m _ _ hc
    refine ⟨-μ, by rw [neg_mul_neg, hμ], ?_⟩
    have hC := clifford_family Z w hpart hn hqe
    rw [hC.anti a _ (fun h => hC.nofix a h.symm), smul_neg, neg_mulVec, neg_smul,
      QC_eq Z w hpart a, QC_eq Z w hpart (qpa Z w hpart hqe a)]
    exact congrArg Neg.neg hJm

set_option backward.proofsInPublic true in
/-- The ordered product of the selected Clifford generators is the product over letters of the
    embedded Clifford monomials. -/
theorem qList_prod (b : ∀ q : Fin w.length, QF Z w[q] → ZMod 2) :
    (((qList Z w).filter (qSel Z w b)).map (QC Z w hpart)).prod =
      (List.ofFn fun q : Fin w.length => Erg (rword Z w partner) ⟨q.val, rword_lt Z w hpart q⟩
        (Z.factor w[q] Z.rslot) (cmono Z w[q] (b q))).prod := by
  rw [filter_map_prod, qList, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext q
  simp only [Function.comp_apply, List.map_ofFn]
  unfold cmono
  rw [Erg_list_prod (rtyp Z w hpart q)]
  congr 1
  apply List.ofFn_inj.mpr
  funext k
  simp only [Function.comp_apply]
  unfold cpow
  by_cases hb : b q ((Fintype.equivFin (QF Z w[q])).symm k) = 1
  · have hs : qSel Z w b (mkQ Z w q ((Fintype.equivFin (QF Z w[q])).symm k)) = true := by
      simp only [qSel, mkQ]; exact decide_eq_true hb
    rw [ite_of hb, hs, ite_of rfl]
    rfl
  · have hs : qSel Z w b (mkQ Z w q ((Fintype.equivFin (QF Z w[q])).symm k)) = false := by
      simp only [qSel, mkQ]; exact decide_eq_false hb
    rw [ite_of_not hb, hs, Erg_one (rtyp Z w hpart q)]
    rfl

set_option backward.proofsInPublic true in
/-- The labelled group elements of the sites, read on the rest. -/
def labA (LG : ∀ t, LabelledGroup (F t)) (h : (q : Fin w.length) → (LG w[q]).D) (q : Fin w.length) :
    Matrix (SpinIdx Z.S' (rword Z w partner)) (SpinIdx Z.S' (rword Z w partner)) ℂ :=
  Erg (rword Z w partner) ⟨q.val, rword_lt Z w hpart q⟩ (Z.factor w[q] Z.rslot)
    (slotU Z w[q] (LG w[q]) (h q))

set_option backward.proofsInPublic true in
/-- The labelled operators supercommute with the Clifford generators. -/
theorem labA_QC (hn : ∀ q : Fin w.length, 0 < S.spin w[q]) (LG : ∀ t, LabelledGroup (F t))
    (h : (q : Fin w.length) → (LG w[q]).D) (q : Fin w.length) (c : QS Z w) :
    labA Z w hpart LG h q * QC Z w hpart c =
      Algebra.Super.sgn ((LG w[q]).deg (h q)) • (QC Z w hpart c * labA Z w hpart LG h q) := by
  by_cases hq : c.1.1 = q
  · obtain ⟨⟨q', i⟩, hc⟩ := c
    simp only at hq
    subst hq
    unfold labA QC
    rw [← Erg_mul (rtyp Z w hpart q'), ← Erg_mul (rtyp Z w hpart q'),
      ← Erg_smul (rtyp Z w hpart q'),
      oddC_slotU Z w[q'] (LG w[q']) (hn q') hc (h q'), smul_smul, Algebra.Super.sgn_mul_self,
      one_smul]
  · unfold labA QC
    have := Erg_comm (by intro e; exact hq (Fin.ext e.symm)) (rtyp Z w hpart q)
      (rtyp Z w hpart c.1.1) (slotU_isHom Z w[q] (LG w[q]) (hn q) (h q))
      (oddC_isHom Z w[c.1.1] c.1.2)
    rwa [mul_one] at this

set_option backward.proofsInPublic true in
/-- **The modulus property of the rest spinor.** -/
theorem rest_modulus (hn : ∀ q : Fin w.length, 0 < S.spin w[q]) (hqe : QueerEq Z w partner)
    (LG : ∀ t, LabelledGroup (F t)) {ψ : SpinIdx S w → ℂ} (hψ : ψ ≠ 0)
    (hlab : ∀ h : (q : Fin w.length) → (LG w[q]).D,
      ModulusZeroOrNorm ψ (List.ofFn fun q => embedAt w q ((LG w[q]).u (h q))).prod)
    (Φ : Fin (firsts Z w partner).length → ℕ → ℕ → ℂ) (χ : SpinIdx Z.S' (rword Z w partner) → ℂ)
    (hprod : ProdForm (firsts Z w partner).length (bword Z w partner)
      (blockT Z (blockOrder Z w partner) w *ᵥ ψ) Φ χ)
    (hχ : ∀ b b', χ b ≠ 0 → χ b' ≠ 0 → tot b = tot b')
    (hJ : ∀ (m : Fin (firsts Z w partner).length) (c c' : Gen), pairCs Z w partner m = [c, c'] →
      ∃ μ : ℂ, μ * μ = 1 ∧
        (Complex.I • (embedH (rword Z w partner) c.1 1 c.2 *
          embedH (rword Z w partner) c'.1 1 c'.2)) *ᵥ χ = μ • χ)
    (E : Fin (rword Z w partner).length →
      Matrix (SpinIdx Z.S' (rword Z w partner)) (SpinIdx Z.S' (rword Z w partner)) ℂ)
    (hEr : ∀ q : Fin w.length, ∃ x : (LG w[q]).D × (QF Z w[q] → ZMod 2),
      E ⟨q.val, rword_lt Z w hpart q⟩ = Erg (rword Z w partner) ⟨q.val, rword_lt Z w hpart q⟩
        (Z.factor w[q] Z.rslot) (slotBasisU Z w[q] (LG w[q]) x))
    (hEp : ∀ p : Fin (rword Z w partner).length, w.length ≤ p.val → E p = 1) :
    ModulusZeroOrNorm χ (List.ofFn E).prod := by
  classical
  choose x hx using hEr
  have hN : w.length ≤ (rword Z w partner).length := by
    rcases Nat.eq_zero_or_pos w.length with h0 | hpos
    · omega
    · have := rword_lt Z w hpart ⟨w.length - 1, by omega⟩
      simp only at this
      omega
  set h : (q : Fin w.length) → (LG w[q]).D := fun q => (x q).1 with hh
  set b : ∀ q : Fin w.length, QF Z w[q] → ZMod 2 := fun q => (x q).2 with hb
  set B : Fin w.length → Matrix (SpinIdx Z.S' (rword Z w partner))
      (SpinIdx Z.S' (rword Z w partner)) ℂ := fun q =>
    Erg (rword Z w partner) ⟨q.val, rword_lt Z w hpart q⟩ (Z.factor w[q] Z.rslot)
      (cmono Z w[q] (b q)) with hB
  -- the factors split into labelled parts and monomials
  have hE : (List.ofFn E).prod = (List.ofFn fun q => labA Z w hpart LG h q * B q).prod := by
    rw [prod_ofFn_trailing_one _ hN E hEp]
    congr 1
    apply List.ofFn_inj.mpr
    funext q
    change E ⟨q.val, rword_lt Z w hpart q⟩ = _
    rw [hx q]
    unfold slotBasisU labA
    exact Erg_mul (rtyp Z w hpart q) _ _
  obtain ⟨c, hc0, hc⟩ := prod_mul_prod_unit w.length (labA Z w hpart LG h) B (fun i j hji =>
    ⟨_, norm_sgn _, Erg_comm (by intro e; exact (ne_of_gt hji) (Fin.ext e))
      (rtyp Z w hpart i) (rtyp Z w hpart j)
      (slotU_isHom Z w[i] (LG w[i]) (hn i) (h i)) (cmono_isHom Z w[j] (b j))⟩)
  have hcne : c ≠ 0 := fun e => by rw [e, norm_zero] at hc0; exact zero_ne_one hc0
  have hE' : (List.ofFn fun q => labA Z w hpart LG h q * B q).prod =
      c⁻¹ • ((List.ofFn (labA Z w hpart LG h)).prod * (List.ofFn B).prod) := by
    rw [hc, smul_smul, inv_mul_cancel₀ hcne, one_smul]
  rw [hE, hE']
  refine modulus_smul (by rw [norm_inv, hc0, inv_one]) ?_
  -- the monomials as Clifford products
  have hK : (List.ofFn B).prod =
      (((qList Z w).filter (qSel Z w b)).map (QC Z w hpart)).prod := (qList_prod Z w hpart b).symm
  rw [hK]
  set Y := (List.ofFn (labA Z w hpart LG h)).prod with hYdef
  set d : ZMod 2 := ∑ q, (LG w[q]).deg (h q) with hd
  have hYC : ∀ a : QS Z w, Y * QC Z w hpart a = Algebra.Super.sgn d • (QC Z w hpart a * Y) := fun a =>
    prod_mul_comm_sgn w.length _ _ _ (fun q => labA_QC Z w hpart hn LG h q a)
  have hYhom : IsHom (PairWord.wpar (rword Z w partner)) d Y :=
    prod_isHom w.length _ _ fun q =>
      Erg_isHom (rtyp Z w hpart q) (slotU_isHom Z w[q] (LG w[q]) (hn q) (h q))
  -- the modulus property for the labelled part
  have hYmod : ModulusZeroOrNorm χ Y := by
    rcases Algebra.Super.zmod2_cases d with h0 | h1
    · have hY0 : IsHom (totP (rword Z w partner)) 0 Y := h0 ▸ hYhom
      have hπ := blockOrder_perm Z w hpart
      obtain ⟨hT1, hT2⟩ := blockT_unitary Z hπ
      set T := blockT Z (blockOrder Z w partner) w with hT
      have hΨ : T *ᵥ ψ ≠ 0 := by
        intro e; apply hψ
        have : ψ = Tᴴ *ᵥ (T *ᵥ ψ) := by rw [mulVec_mulVec, hT1, one_mulVec]
        rw [this, e, mulVec_zero]
      obtain ⟨N, hN⟩ := expect_ThM _ _ (bword_len Z w hpart) (T *ᵥ ψ) Φ χ hprod
      refine modulus_of_ThM hΨ hN (ThM_one _ _ (bword_len Z w hpart)) hY0 ?_
      have hconj : ThM (firsts Z w partner).length (bword Z w partner) Y =
          T * (List.ofFn fun q => embedAt w q ((LG w[q]).u (h q))).prod * Tᴴ := by
        rw [conj_ofFn_prod T hT1 hT2, hYdef, ThM_ofFn_prod _ _ (bword_len Z w hpart)]
        congr 1
        apply List.ofFn_inj.mpr
        funext q
        exact (labelled_one Z w hpart hn LG q (h q)).symm
      have hnorm : star (T *ᵥ ψ) ⬝ᵥ (T *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
        have := conj_dot T hT1 1 ψ
        rwa [Matrix.mul_one, hT2, one_mulVec, one_mulVec] at this
      unfold ModulusZeroOrNorm
      rw [hconj, conj_dot T hT1, hnorm]
      exact hlab h
    · left
      rw [norm_eq_zero]
      exact dot_odd_zero (h1 ▸ hYhom) hχ
  -- the Clifford monomial
  have hC := clifford_family Z w hpart hn hqe
  have hJq := qJ Z w hpart hn hqe hJ
  have nd : ((qList Z w).filter (qSel Z w b)).Nodup := (qList_nodup Z w).filter _
  by_cases hcl : ∀ a ∈ (qList Z w).filter (qSel Z w b), qpa Z w hpart hqe a ∈
      (qList Z w).filter (qSel Z w b)
  · obtain ⟨ν, hν, hKχ⟩ := clifford_phase hC χ hJq _ nd hcl
    unfold ModulusZeroOrNorm at hYmod ⊢
    rw [← mulVec_mulVec, hKχ, mulVec_smul, dotProduct_smul, smul_eq_mul, norm_mul, hν, one_mul]
    exact hYmod
  · push Not at hcl
    obtain ⟨a, ha, hpa⟩ := hcl
    left
    rw [clifford_zero hC χ a (hJq a) Y (Algebra.Super.sgn d) (Algebra.Super.sgn_mul_self d) hYC _ nd ha hpa,
      norm_zero]

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
