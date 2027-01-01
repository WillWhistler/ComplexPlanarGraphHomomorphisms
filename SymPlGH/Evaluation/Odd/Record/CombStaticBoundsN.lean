module

public import SymPlGH.Evaluation.Odd.Record.NeutralCornerBoundAt
public import SymPlGH.Evaluation.Odd.Record.ChainHeightsR
public import SymPlGH.Evaluation.Odd.Record.NeutralProgramsAt
public import SymPlGH.Evaluation.Odd.Record.NeutralKeyLevelsAt
public import SymPlGH.Evaluation.Odd.Record.CombStaticBoundsAt

/-!
# The bounds of the neutral combs at a member

Theorem 15.20 and Lemma 15.24 with its proof (all resulting bit lengths are polynomial).

The static data of the neutral combs at a member (`combStaticN`) has the bounds `CombBoundsR` of the cap of the comb
over the neutral representation, with constants independent of the word, the class function and the corners
(`PhaseComp.exists_combBoundsN`), for passage coefficients with coordinate bounds geometric in the length of the
word, given the rank of the idempotent actual endomorphisms of neutral words:

* the keys of the two actions of the comb of a word `W` are keys of the level `|W| + 1`
  (`NeutralWire.keyBounded_combKeysLR`), raised to the level `|A.nw W| + |W|` of the word; so are the left and the right
  multiplications by the class three-cycles, test keys of the comb, which bound the corners
  (`PhaseComp.exists_nAct_corner_bound`) and the families of the comb (`PhaseComp.famBounded_combTreeKR`);
* the corner projections have rank `(rank X)² dim (e R)` (`PhaseComp.rank_cor_corner_poly`);
* the matrices of the flagged members of the chain are operators of the cubic budget (`exists_zN_opBoundedR`), and so
  are the candidates (`exists_rep_sTen_boundR`), the passage coefficients and the products of the left
  multiplications by the flagged members with them;
* the values of the letters, their labels and their records range over finite sets.

With the cap of the comb (`PhaseComp.exists_combTreeKR_cap`) the fold of the neutral comb as a program returns the
value of its root for one cap `K` (`PhaseComp.exists_combFoldPN_run_of_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The entries of the labels of a word -/

namespace RecordDatum

/-- **The entries of all labels of a word of letters**: register codes below `|R|`, letter coordinates below the
dimension of their letter. -/
theorem allLabelsW_entries {dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax) :
    ∀ (w : List (Fin R.letters)), ∀ ℓ ∈ R.allLabelsW w, ∀ p ∈ ℓ,
      p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax
  | [], ℓ, hℓ, p, hp => by
    simp only [allLabelsW, List.mem_singleton] at hℓ
    subst hℓ
    simp at hp
  | a :: w, ℓ, hℓ, p, hp => by
    simp only [allLabelsW, List.mem_flatMap, List.mem_range, List.mem_map] at hℓ
    obtain ⟨r, hr, q, hq, ℓ', hℓ', rfl⟩ := hℓ
    rcases List.mem_cons.mp hp with rfl | hp
    · have := hdmax a
      constructor <;> simp only <;> omega
    · exact allLabelsW_entries hdmax w ℓ' hℓ' p hp

end RecordDatum

namespace PhaseComp

open VerificationData (classThreeCycles length_sel₁_le)
open VerShared (opCoords classAverageOp permOp)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (MatBound KeyBounded OpBounded FamBounded KeyEntries famConst
  heightBase entryConst hatConst keyBounded_of_geom exists_coordinateBound_fintype exists_bound_of_fintype sDen sNum
  card_wordIdx_le pow_le_two_pow_mul mul_le_two_pow_add keyEntries_mkey_of_le keyEntries_hatKey_of_le
  blocksOfC_mkey_mul_hatKey)
open VerificationData (famBounded_one_of)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

namespace NeutralWire

variable {N NR : C.NeutralWire}

/-- Key bounds along an equality of words. -/
theorem keyBounded_ncastOps {U W : List (Fin V.pieces)} (h : U = W)
    {l : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw U)) (R.Reg × WordIdx R.letterDim (A.nw U)) L.K)}
    {D₀ B₀ T σ : ℕ} (hl : ∀ X ∈ l, KeyBounded D₀ B₀ T σ X) : ∀ X ∈ A.ncastOps h l, KeyBounded D₀ B₀ T σ X := by
  subst h
  exact hl

/-- **The keys of the two actions of the comb of a word are keys of the level of its number of leaves** (Theorem 15.20),
one more than its length. -/
theorem keyBounded_combKeysLR (hA : A.Laws) (hN : N.CutLaw) (hNR : NR.CutLaw) {D₀ B₀ T : ℕ} (hD₀ : 0 < D₀)
    (hT : Fintype.card R.Reg * A.winBound ≤ T) (hT1 : A.winBound ≤ T) (hT2 : 1 ≤ T)
    (hleafN : ∀ U : List (Fin V.pieces), U.length ≤ 1 → ∀ K ∈ N.keysAt (.leaf U), MatBound (recPres L) D₀ B₀ K)
    (hleafR : ∀ U : List (Fin V.pieces), U.length ≤ 1 → ∀ K ∈ NR.keysAt (.leaf U), MatBound (recPres L) D₀ B₀ K)
    (W : List (Fin V.pieces)) : ∀ X ∈ combKeysLR N NR W, KeyBounded D₀ B₀ T (W.length + 1) X := by
  intro X hX
  rcases List.mem_append.mp hX with hX | hX
  · have h := keysAt_bounded_of_leaf hA hN hD₀ hT hT1 hT2 hleafN (ITree.combTree W) (ITree.smallLeaves_combTree W)
    rw [ITree.leaves_length_combTree] at h
    exact keyBounded_ncastOps (ITree.word_combTree W) h X hX
  · have h := keysAt_bounded_of_leaf hA hNR hD₀ hT hT1 hT2 hleafR (ITree.combTree W) (ITree.smallLeaves_combTree W)
    rw [ITree.leaves_length_combTree] at h
    exact keyBounded_ncastOps (ITree.word_combTree W) h X hX

end NeutralWire


/-! ## The values of the letters and the static bounds -/

section Letters

/-- **The neutral words of the pieces bound the words** when they are nonempty. -/
theorem length_le_length_nw (hnw : ∀ b, A.nw [b] ≠ []) : ∀ U : List (Fin V.pieces), U.length ≤ (A.nw U).length
  | [] => Nat.zero_le _
  | b :: U => by
    have h := length_le_length_nw hnw U
    rw [show b :: U = [b] ++ U from rfl, A.nw_append, List.length_append, List.length_append, List.length_singleton]
    have := List.length_pos_of_ne_nil (hnw b)
    omega

variable (C) in
/-- **One coordinate bound of the families of all labels at the unit states of the pieces**: the pieces are finitely
many. -/
theorem exists_leafFamN_bound : ∃ D B : ℕ, 0 < D ∧ ∀ (b : Fin V.pieces) (s : Fin (R.allLabelsW (A.nw [b])).length),
    MatBound (recPres L) D B ((neutralRep C).labelFamily [b] (NMor.unitWord C [b]).1 (R.allLabelsW (A.nw [b])) s) := by
  classical
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : (Σ b : Fin V.pieces, Fin (R.allLabelsW (A.nw [b])).length ×
        (R.Reg × WordIdx R.letterDim (A.nw [b])) × (R.Reg × Unit)) =>
      (neutralRep C).labelFamily [x.1] (NMor.unitWord C [x.1]).1 (R.allLabelsW (A.nw [x.1])) x.2.1 x.2.2.1 x.2.2.2
  exact ⟨D, B, hD, fun b s => ⟨hD, fun p q => h ⟨b, s, p, q⟩⟩⟩

variable (N NR : C.NeutralWire) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × WordIdx R.letterDim (A.nw [b])) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.nw W)) (R.Reg × WordIdx R.letterDim (A.nw W)) L.K)

/-- **The values of the letters as right children of the neutral combs have one size bound**, their records too. -/
theorem exists_combRvalN_size : ∃ c : ℕ, ∀ b : Fin V.pieces,
    (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size
      (combRvalN N NR Xs Pi b) ≤ c ∧ (CombExt.combEBits (recPres L)).size (combRvalN N NR Xs Pi b).2 ≤ c := by
  obtain ⟨c, hc⟩ := exists_bound_of_fintype fun b : Fin V.pieces =>
    (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size
      (combRvalN N NR Xs Pi b) + (CombExt.combEBits (recPres L)).size (combRvalN N NR Xs Pi b).2
  exact ⟨c, fun b => ⟨(Nat.le_add_right _ _).trans (hc b), (Nat.le_add_left _ _).trans (hc b)⟩⟩

/-- **The values of the first letters of the neutral combs have one size bound**, their records too. -/
theorem exists_combFvalN_size : ∃ c : ℕ, ∀ a : Fin V.pieces,
    (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size
      (combFvalN N NR Xs Pi a) ≤ c ∧ (CombExt.combEBits (recPres L)).size (combFvalN N NR Xs Pi a).2 ≤ c := by
  obtain ⟨c, hc⟩ := exists_bound_of_fintype fun a : Fin V.pieces =>
    (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size
      (combFvalN N NR Xs Pi a) + (CombExt.combEBits (recPres L)).size (combFvalN N NR Xs Pi a).2
  exact ⟨c, fun a => ⟨(Nat.le_add_right _ _).trans (hc a), (Nat.le_add_left _ _).trans (hc a)⟩⟩

end Letters

/-- **The comb over a representation is within the static bounds** when its first letter, its right letters and its
schemes are. -/
theorem staticOK_combTreeKR {ρ : ElemRep A} {Rch : List (Fin V.pieces) → Prop} {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] {d : ℕ} (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) {BS BL : ℕ}
    (hf : (CombExt.combEBits (recPres L)).size (St.fval (a 0) (cl 0)).2 ≤ BL)
    (hr : ∀ j, (CombExt.combEBits (recPres L)).size (St.rval (pfx a (j + 1)) (a (j + 1)) (cl (j + 1))).2 ≤ BL)
    (n : ℕ) (hs : ∀ j < n, (St.sch (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2))).length ≤ BS) :
    ∀ k ≤ n, CombExt.StaticOK (recPres L) R.conj (Fintype.card R.Reg) d V.pieces BS BL (combTreeKR St a cl (k + 1))
  | 0, _ => hf
  | k + 1, hk => ⟨hs k (by omega), staticOK_combTreeKR St a cl hf hr n hs k (by omega), hr k⟩


/-! ## The bounds of the neutral combs -/

section Bounds

variable (N NR : C.NeutralWire) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × WordIdx R.letterDim (A.nw [b])) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.nw W)) (R.Reg × WordIdx R.letterDim (A.nw W)) L.K)
  {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The static data of the neutral combs at a member has the bounds of the cap of the comb** (Lemma 15.24
with its proof, Theorem 15.20) with constants independent of the word, the class function and the corners, for
passage coefficients with coordinate bounds geometric in the length of the word, given the rank of the idempotent
actual endomorphisms of neutral words: the families of the joins at the levels of the prefixes
(`famBounded_combTreeKR`), the ranks of their corner projections (`rank_cor_corner_poly`), the keys of the two actions
of the comb of the level of its leaves raised to the level of the word (`NeutralWire.keyBounded_combKeysLR`),
`2 codeCount` of them; the candidates, the passage coefficients and the derived keys of one cubic budget, through the
corner bound (`exists_nAct_corner_bound`), the matrices of the flagged members (`exists_zN_opBoundedR`), the candidate
bound (`exists_rep_sTen_boundR`) and the right-linearity of the left multiplications by open-end elements; no vectors;
the letters over finitely many pieces. -/
theorem exists_combBoundsN (hA : A.Laws) (hN : N.Laws) (hNR : NR.LawsR) (hρ : (neutralRep C).Laws C fun _ => True)
    (hnw : ∀ b, A.nw [b] ≠ []) (code : Cl → ℕ) (hcode : Function.Injective code) (hd : 0 < d) {dmax : ℕ}
    (hdmax : ∀ x, R.letterDim x ≤ dmax) {d' : ℕ} (hd' : ∀ x, V.spin x ≤ d') {Eπ Fπ γπ δπ : ℕ} (hEπ : 0 < Eπ)
    (hγπ : 0 < γπ)
    (hPi : ∀ (W : List (Fin V.pieces)) (b : Fin V.pieces) (k' g : Fin d),
      MatBound (recPres L) (Eπ * γπ ^ W.length) (Fπ * δπ ^ W.length) (Pi W b k' g))
    (hrank : ∀ {U : List (Fin V.pieces)}, C.LiveWord U →
      ∀ P : C.NMor U U, P.comp P = P → (atUnit (R.regAlgebra laws) P.1).rank = P.ω.rank * (R.leftMul C.comp).rank)
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) :
    ∃ Kf cρ kρ Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl : ℕ, ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
      (Dn : ∀ k, C.NMor [] (pfx a k)) {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K},
      ElemLawsR G letCut (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl Dn xs →
      CombBoundsR (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl Dn xs
        Kf cρ kρ Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl := by
  classical
  -- the keys of the leaves and the windows
  obtain ⟨D₁, B₁, hD₁, hleaf₁⟩ := NeutralWire.exists_leafKeysAt_bound N
  obtain ⟨D₂, B₂, hD₂, hleaf₂⟩ := NeutralWire.exists_leafKeysAt_bound NR
  obtain ⟨D₀, hD₀def⟩ : ∃ D₀ : ℕ, D₀ = D₁ * D₂ := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀def⟩ : ∃ B₀ : ℕ, B₀ = B₁ * D₂ + B₂ * D₁ + D₀ * sDen (recPres L) := ⟨_, rfl⟩
  have hD₀ : 0 < D₀ := hD₀def ▸ Nat.mul_pos hD₁ hD₂
  have hB₀ : D₀ * sDen (recPres L) ≤ B₀ := by rw [hB₀def]; exact Nat.le_add_left _ _
  have hleafN : ∀ U : List (Fin V.pieces), U.length ≤ 1 → ∀ K ∈ N.keysAt (.leaf U), MatBound (recPres L) D₀ B₀ K :=
    fun U hU K hK => hD₀def ▸ ((hleaf₁ U hU K hK).scale D₂ hD₂).of_le (by rw [hB₀def]; omega)
  have hleafR : ∀ U : List (Fin V.pieces), U.length ≤ 1 → ∀ K ∈ NR.keysAt (.leaf U),
      MatBound (recPres L) D₀ B₀ K :=
    fun U hU K hK => ((hleaf₂ U hU K hK).scale D₁ hD₁).of_eq_le (by rw [hD₀def, mul_comm]) (by rw [hB₀def]; omega)
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = Fintype.card R.Reg * A.winBound + A.winBound + 1 := ⟨_, rfl⟩
  have hT : Fintype.card R.Reg * A.winBound ≤ T := by omega
  have hT1 : A.winBound ≤ T := by omega
  have hT2 : 1 ≤ T := by omega
  have hkey := fun W => NeutralWire.keyBounded_combKeysLR hA hN.toCutLaw hNR.toCutLaw hD₀ hT hT1 hT2 hleafN hleafR W
  -- the corners and the families of the letters
  obtain ⟨Kq, hKq⟩ := exists_nAct_corner_bound (C := C) hA hρ Cl (D₀ := D₀) (B₀ := B₀) (T := T) hdmax
  obtain ⟨Dl, Bl, hDl, hl⟩ := exists_leafFamN_bound C
  obtain ⟨Kf₀, hKf₀⟩ : ∃ Kf₀ : ℕ, Kf₀ = 2 * famConst L R D₀ B₀ T dmax + Dl + Bl := ⟨_, rfl⟩
  -- the actions of the letter families
  obtain ⟨Dv, Bv, hDv, hXv⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : (Σ b : Fin V.pieces, Fin d × WordIdx R.letterDim (A.nw [b]) ×
        (R.Reg × WordIdx R.letterDim (A.nw [b]))) =>
      (Xs x.1 x.2.1 *ᵥ RightLinVec.unitVec x.2.2.1) x.2.2.2
  obtain ⟨Dx, Bx, hDx, hXm⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : (Σ b : Fin V.pieces, Fin d × (R.Reg × WordIdx R.letterDim (A.nw [b])) ×
        (R.Reg × WordIdx R.letterDim (A.nw [b]))) =>
      Xs x.1 x.2.1 x.2.2.1 x.2.2.2
  -- the neutral words and the chain
  obtain ⟨qw, hqw⟩ := A.exists_length_nw_le
  obtain ⟨Kz, hKz⟩ := exists_zN_opBoundedR (C := C) (ρ := neutralRep C) (Rch := fun _ => True) (Cl := Cl) hd hEπ hγπ
    hDv (qw := qw) (Fπ := Fπ) (δπ := δπ) (Bv := Bv) (Dx := Dx) (Bx := Bx) Kq
  obtain ⟨c, hc⟩ := exists_rep_sTen_boundR (C := C) (ρ := neutralRep C) (Rch := fun _ => True) (Cl := Cl) (d := d)
    (qw := qw) hEπ hγπ hDv (Fπ := Fπ) (δπ := δπ) (Bv := Bv)
  have hc' : c ≤ 2 ^ Nat.size c := (Nat.lt_size_self c).le
  -- the passage coefficients
  obtain ⟨Kp, hKp⟩ : ∃ Kp : ℕ, Kp = 8 * (5 * Nat.size (heightBase L R (Eπ * γπ)
      ((Fπ + 1) * (δπ + 1) * Eπ * γπ * sDen (recPres L)) 1 dmax)) := ⟨_, rfl⟩
  have hpiOp : ∀ (W : List (Fin V.pieces)) (b : Fin V.pieces) (k' g : Fin d),
      OpBounded Kp W.length (Pi W b k' g) := by
    intro W b k' g
    rw [hKp]
    exact (KeyBounded.op_bounded (R := R) (dmax := dmax) (keyBounded_of_geom hEπ hγπ (hPi W b k' g))
      le_rfl).succ_level
  -- the coordinates of the words
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ, lam = Nat.size (Fintype.card R.Reg + dmax + (recPres L).dimension +
      sDen (recPres L) + sNum (recPres L)) := ⟨_, rfl⟩
  have hΛ : Fintype.card R.Reg + dmax + (recPres L).dimension + sDen (recPres L) + sNum (recPres L) < 2 ^ lam := by
    rw [hlam]
    exact Nat.lt_size_self _
  have hc₀ : Fintype.card R.Reg ≤ 2 ^ lam := by omega
  have hdm' : dmax ≤ 2 ^ lam := by omega
  have hdim : (recPres L).dimension ≤ 2 ^ lam := by omega
  have hsD : sDen (recPres L) ≤ 2 ^ lam := by omega
  have hsN : sNum (recPres L) ≤ 2 ^ lam := by omega
  have hcard : ∀ w : List (Fin R.letters),
      Fintype.card (R.Reg × WordIdx R.letterDim w) ≤ 2 ^ (lam * (w.length + 1)) := by
    intro w
    rw [Fintype.card_prod]
    calc Fintype.card R.Reg * Fintype.card (WordIdx R.letterDim w) ≤ 2 ^ lam * 2 ^ (lam * w.length) :=
          Nat.mul_le_mul hc₀ ((card_wordIdx_le R.letterDim hdmax w).trans (pow_le_two_pow_mul hdm'))
      _ = 2 ^ (lam * (w.length + 1)) := by
        rw [← pow_add]
        congr 1
        ring
  -- one budget for the candidates, the passage coefficients and the derived keys
  obtain ⟨Kall, hKall⟩ : ∃ Kall : ℕ, Kall = Kz + 2 * Nat.size c + Kp + (Kz + Kp + 4 * lam) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ, ∀ n, A.codeCount n ≤ cc * (n + 1) ^ 3 := ⟨_, PhaseAction.codeCount_le⟩
  obtain ⟨cf₁, hcf₁⟩ := exists_combFvalN_size N NR Xs Pi (d := d)
  obtain ⟨cr₁, hcr₁⟩ := exists_combRvalN_size N NR Xs Pi (d := d)
  refine ⟨Kf₀, 4 ^ Fintype.card Cl * (R.leftMul C.comp).rank, 2 * (d' * Fintype.card Cl),
    5 * Nat.size (heightBase L R D₀ B₀ T dmax),
    entryConst L R dmax (8 * Kf₀) (8 * Kall) + hatConst L R dmax (8 * Kf₀) (8 * Kall), 0, 0,
    Fintype.card R.Reg + dmax, 2 * cc, 3, d + 1, cf₁ + cr₁, 2 * cc, 3, cf₁ + cr₁,
    fun a cl Dn {G letCut} Λ => ?_⟩
  generalize hSt : combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode = St at Λ ⊢
  -- the fields of the static data
  have hops : ∀ W cls, St.ops W cls = NeutralWire.combKeysLR N NR W := by
    subst hSt
    exact fun _ _ => rfl
  have hvops : ∀ W cls, St.vops W cls = [] := by
    subst hSt
    exact fun _ _ => rfl
  have hfval : ∀ b c', St.fval b c' = combFvalN N NR Xs Pi b := by
    subst hSt
    exact fun _ _ => rfl
  have hrval : ∀ A' b c', St.rval A' b c' = combRvalN N NR Xs Pi b := by
    subst hSt
    exact fun _ _ _ => rfl
  have hletCor : ∀ A' b, St.letCor A' b = (NMor.unitWord C [b]).1 := by
    subst hSt
    exact fun _ _ => rfl
  have hsch : ∀ W b cls, St.sch W b cls = A.schOfLR W.length 1 := by
    subst hSt
    exact fun _ _ _ => rfl
  have hPiSt : ∀ W b k' g, St.Pi W b k' g = Pi W b k' g := by
    subst hSt
    exact fun _ _ _ _ => rfl
  have hPi' : ∀ (W : List (Fin V.pieces)) (b : Fin V.pieces) (k' g : Fin d),
      MatBound (recPres L) (Eπ * γπ ^ W.length) (Fπ * δπ ^ W.length) (St.Pi W b k' g) := by
    intro W b k' g
    rw [hPiSt]
    exact hPi W b k' g
  have hXs' : ∀ (b : Fin V.pieces) (k' : Fin d) (j : WordIdx R.letterDim ((neutralRep C).wm.w [b]))
      (q : R.Reg × WordIdx R.letterDim ((neutralRep C).wm.w [b])),
      (recPres L).CoordinateBound Dv Bv ((St.Xs b k' *ᵥ RightLinVec.unitVec j) q) := by
    subst hSt
    exact fun b k' j q => hXv ⟨b, k', j, q⟩
  have hXsM' : ∀ (b : Fin V.pieces) (k' : Fin d), MatBound (recPres L) Dx Bx (St.Xs b k') := by
    subst hSt
    exact fun b k' => ⟨hDx, fun p q => hXm ⟨b, k', p, q⟩⟩
  have hqw' : ∀ U : List (Fin V.pieces), ((neutralRep C).wm.w U).length ≤ qw * U.length := hqw
  have hwm : ∀ b : Fin V.pieces, 1 ≤ ((neutralRep C).wm.w [b]).length := fun b =>
    List.length_pos_of_ne_nil (hnw b)
  -- the levels of the prefixes
  have hlev : ∀ U : List (Fin V.pieces), U ≠ [] → U.length + 1 ≤ (neutralRep C).level U := by
    intro U hU
    have h1 := length_le_length_nw hnw U
    have h2 : 1 ≤ U.length := List.length_pos_of_ne_nil hU
    show U.length + 1 ≤ (A.nw U).length + U.length
    omega
  have hpfx_ne : ∀ k, pfx a (k + 1) ≠ [] := fun k h => by
    have := congrArg List.length h
    rw [length_pfx] at this
    simp at this
  -- the test keys of the prefixes
  have htestN : ∀ k, ∀ g ∈ classThreeCycles (clsPfx cl a k), ∀ S : C.NMor [] (pfx a k),
      S.ω = opCoords (pfx a k) (V.permOp (pfx a k) g) →
        KeyBounded D₀ B₀ T ((pfx a k).length + 1) (nAct C (pfx a k) S.1) ∧
          KeyBounded D₀ B₀ T ((pfx a k).length + 1) (nActR C (pfx a k) S.1) := by
    intro k g hg S hS
    obtain ⟨ts, -, -, -, -, hts, -⟩ := NeutralWire.combKeysLR_tests (N := N) (NR := NR) hA (pfx a k) (Λ.liveP k)
      (clsPfx cl a k) code hcode (clsPfx_refines cl a Λ.hcl k)
    obtain ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ := hts g hg S hS
    rw [NeutralWire.atUnit_nrep hN] at hq
    rw [NeutralWire.atUnit_nrepR hNR] at hq'
    exact ⟨hq ▸ hkey _ _ (List.get_mem _ _), hq' ▸ hkey _ _ (List.get_mem _ _)⟩
  -- the corner elements of the prefixes
  have hq : ∀ k, ∃ D B : ℕ, MatBound (recPres L) D B ((neutralRep C).rep (pfx a k) (Dn k).1) ∧
      D ≤ 2 ^ (Kq * (k + 1) ^ 2) ∧ B ≤ 2 ^ (Kq * (k + 1) ^ 2) := by
    intro k
    have h := hKq (pfx a k) (clsPfx cl a k) (clsPfx_refines cl a Λ.hcl k) (Dn k) (Λ.liveP k) (Λ.hD k)
      (fun g hg => (htestN k g hg _ (classCycleState_ω (pfx a k) (clsPfx cl a k)
        (clsPfx_refines cl a Λ.hcl k) (Λ.liveP k) hg)).1)
    rw [length_pfx] at h
    exact h
  -- the families of the joins
  have hfam : ∀ k, FamBounded Kf₀ ((neutralRep C).level (pfx a (k + 2)))
      ((neutralRep C).labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 (combEvalR St a cl (k + 2)).1.2.2) := by
    have hKf : 2 * famConst L R D₀ B₀ T dmax ≤ Kf₀ := by omega
    have h := famBounded_combTreeKR Λ hd hdmax hKf
      (fun k g hg S hS => by
        obtain ⟨h1, h2⟩ := htestN (k + 2) g hg S hS
        have hl' := hlev (pfx a (k + 2)) (hpfx_ne (k + 1))
        exact ⟨h1.of_level_le hD₀ (Nat.succ_pos _) hl' hT2 hB₀, h2.of_level_le hD₀ (Nat.succ_pos _) hl' hT2 hB₀⟩)
      (by
        -- the first letter: its corner is the unit state of the piece
        have hcl1 : clsPfx cl a 1 = fun _ => cl 0 := by
          funext x
          have hx : x.val = 0 := by
            have h := x.isLt
            have h1 : (pfx a 1).length = 1 := length_pfx a 1
            omega
          show cl x.val = cl 0
          rw [hx]
        have hD1 := Λ.hD 1
        rw [hcl1] at hD1
        have e1 : Dn 1 = NMor.unitWord C [a 0] := eq_unitWord_single (a := a 0) (cl 0) (Dn 1) hD1
        rw [hfval, e1]
        exact (famBounded_one_of hDl (by omega) (hl (a 0))).level_mono
          ((Nat.le_add_left 1 _).trans (hlev (pfx a 1) (hpfx_ne 0))))
      (fun k => by
        -- a right letter: its corner is the unit state of the piece
        rw [hletCor, hrval]
        exact (famBounded_one_of hDl (by omega) (hl (a (k + 1)))).level_mono (ElemRep.one_le_level_single _))
    intro k
    exact h (k + 1)
  -- the levels and the families on the words of the prefixes
  have hfr : ∀ k i, R.RightLinVec laws ((neutralRep C).labelFamily (pfx a (k + 2)) (Dn (k + 2)).1
      (combEvalR St a cl (k + 2)).1.2.2 i) :=
    fun k i => ElemRep.rightLinVec_cor_nmor hA hρ (Dn (k + 2)) (rightLinVec_ambVec laws _ _)
  have hwl : ∀ k, ((neutralRep C).wm.w (pfx a (k + 2))).length ≤ (neutralRep C).level (pfx a (k + 2)) :=
    fun k => ElemRep.length_wm_le_level _
  have hw2 : ∀ k, (neutralRep C).level (pfx a (k + 2)) ≤ 2 * ((neutralRep C).wm.w (pfx a (k + 2))).length :=
    fun k => ElemRep.level_le_two_mul hwm _
  have hkl : ∀ k, k + 2 ≤ (neutralRep C).level (pfx a (k + 2)) := fun k =>
    (show k + 2 ≤ (pfx a (k + 2)).length by rw [length_pfx]).trans (ElemRep.length_le_level _)
  have hKc : Kz + 2 * Nat.size c ≤ Kall := by omega
  have hKpA : Kp ≤ Kall := by omega
  have hKdA : Kz + Kp + 4 * lam ≤ Kall := by omega
  refine ⟨hfam, fun k => ?_, fun k Y hY => ?_, fun k => ?_, fun k e g => ?_, fun k a' k' g => ?_,
    fun k c' a' k' g => ?_, fun k u hu => ?_, fun k => ?_, fun ℓ hℓ p hp => ?_, fun A' b c' ℓ hℓ p hp => ?_, ?_, ?_,
    fun A' b c' => ?_, fun k N' _ hk => ?_⟩
  · -- the ranks of the corner projections
    have h := rank_cor_corner_poly hA hrank (Λ.liveP (k + 2)) (clsPfx cl a (k + 2))
      (clsPfx_refines cl a Λ.hcl (k + 2)) (Dn (k + 2)) (Λ.hD (k + 2)) d' (fun _ => hd' _)
    refine h.trans ?_
    have hU : (pfx a (k + 2)).length ≤ (neutralRep C).level (pfx a (k + 2)) := ElemRep.length_le_level _
    have e1 : ((2 * ((pfx a (k + 2)).length + 1) ^ d') ^ Fintype.card Cl) ^ 2 =
        4 ^ Fintype.card Cl * ((pfx a (k + 2)).length + 1) ^ (2 * (d' * Fintype.card Cl)) := by
      rw [← pow_mul, mul_pow, ← pow_mul, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
      ring_nf
    rw [e1]
    calc 4 ^ Fintype.card Cl * ((pfx a (k + 2)).length + 1) ^ (2 * (d' * Fintype.card Cl)) *
          (R.leftMul C.comp).rank
        = 4 ^ Fintype.card Cl * (R.leftMul C.comp).rank *
            ((pfx a (k + 2)).length + 1) ^ (2 * (d' * Fintype.card Cl)) := by ring
      _ ≤ 4 ^ Fintype.card Cl * (R.leftMul C.comp).rank *
            ((neutralRep C).level (pfx a (k + 2)) + 1) ^ (2 * (d' * Fintype.card Cl)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hU) _)
  · -- the static keys of the joins
    rw [hops] at hY
    exact (KeyBounded.op_bounded (R := R) (dmax := dmax) (hkey (pfx a (k + 2)) Y hY) le_rfl).of_level_le
      (hlev (pfx a (k + 2)) (hpfx_ne (k + 1)))
  · -- the number of the static keys
    have hlen : (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length = 2 * A.codeCount (k + 2) := by
      rw [hops]
      exact (NeutralWire.length_combKeysLR (pfx a (k + 2))).trans (by rw [length_pfx])
    rw [hlen]
    calc 2 * A.codeCount (k + 2) ≤ 2 * (cc * (k + 2 + 1) ^ 3) := Nat.mul_le_mul_left _ (hcc _)
      _ ≤ 2 * cc * ((neutralRep C).level (pfx a (k + 2)) + 1) ^ 3 := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (hkl k)) 3)
  · -- the candidate keys
    obtain ⟨D, B, hm, hD, hB⟩ := hKz St a cl Dn xs Λ hqw' hPi' hXs' hXsM' hq (combEvalR St a cl (k + 1)).2.2.2
      (k + 1) e
    obtain ⟨hy, hyc⟩ := isOE_zN_nmor Λ.hA Dn Λ.isOE_xs (combEvalR St a cl (k + 1)).2.2.2 (k + 1) e
    have hS := hc St a cl Dn xs Λ hqw' hPi' hXs' k g _ D B hy hyc hm
    have hop : OpBounded Kall (k + 2) _ := ⟨_, _, hS,
      (mul_le_two_pow_add hD (pow_le_two_pow_mul hc')).trans (Nat.pow_le_pow_right (by norm_num)
        ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans (PhaseWire.cand_exp_le hKc))),
      (mul_le_two_pow_add hB (pow_le_two_pow_mul hc')).trans (Nat.pow_le_pow_right (by norm_num)
        (PhaseWire.cand_exp_le hKc))⟩
    exact (keyEntries_mkey_of_le hdmax (hwl k) (hw2 k) _ (hfam k) (hop.of_level_le (hkl k))).mono
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · -- the hatted passage coefficients
    rw [hPiSt]
    have hp := ((hpiOp (pfx a (k + 2)) a' k' g).of_level_eq (length_pfx a (k + 2))).of_level_le (hkl k)
    exact (keyEntries_hatKey_of_le laws hdmax (hwl k) (hw2 k) _ (hfr k) (hfam k) (hp.mono hKpA)).mono
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · -- the derived keys
    rw [hPiSt]
    have hz := (hKz St a cl Dn xs Λ hqw' hPi' hXs' hXsM' hq (combEvalR St a cl (k + 2)).2.2.2 (k + 2) c').of_level_le
      (hkl k)
    have hp := ((hpiOp (pfx a (k + 2)) a' k' g).of_level_eq (length_pfx a (k + 2))).of_level_le (hkl k)
    have hk' : Fintype.card (R.Reg × WordIdx R.letterDim ((neutralRep C).wm.w (pfx a (k + 2)))) ≤
        2 ^ (lam * ((neutralRep C).level (pfx a (k + 2)) + 1)) :=
      (hcard _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hwl k))))
    have hZP := (hz.mul hp hk' hdim hsD hsN).mono hKdA
    have hZ := olin_lmul (C := C) (pfx a (k + 2))
      (isOE_zN_nmor (d := d) Λ.hA Dn Λ.isOE_xs (combEvalR St a cl (k + 2)).2.2.2 (k + 2) c').1.2.1
      (C.actual_bimodule _ (NMor.id C (pfx a (k + 2))).2).2.2
    intro j j' t t'
    erw [blocksOfC_mkey_mul_hatKey laws _ (hfr k) (Z := (neutralRep C).rep (pfx a (k + 2)) _) hZ]
    exact (keyEntries_hatKey_of_le laws hdmax (hwl k) (hw2 k) _ (hfr k) (hfam k) hZP).mono
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) j j' t t'
  · -- no vectors
    rw [hvops] at hu
    simp at hu
  · -- the number of the vectors
    rw [hvops]
    rfl
  · -- the labels of the first letter
    rw [hfval] at hℓ
    exact RecordDatum.allLabelsW_entries hdmax (A.nw [a 0]) ℓ hℓ p hp
  · -- the labels of the right letters
    rw [hrval] at hℓ
    exact RecordDatum.allLabelsW_entries hdmax (A.nw [b]) ℓ hℓ p hp
  · -- the flags of the first letter
    rw [hfval]
    show ((CombExt.opSel _ _).map Fin.val).length ≤ d + 1
    rw [List.length_map]
    exact (length_sel₁_le _).trans (Nat.le_of_eq (congrArg Nat.succ List.length_ofFn))
  · -- the size of the first letter
    rw [hfval]
    exact (hcf₁ (a 0)).1.trans (Nat.le_add_right _ _)
  · -- the size of the right letters
    rw [hrval]
    exact (hcr₁ b).1.trans (Nat.le_add_left _ _)
  · -- the static bounds
    have hBL : cf₁ + cr₁ ≤ (cf₁ + cr₁) * (N' + 1) ^ (cf₁ + cr₁) :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
    refine staticOK_combTreeKR St a cl ?_ (fun j => ?_) k (fun j hj => ?_) k le_rfl
    · rw [hfval]
      exact (hcf₁ (a 0)).2.trans ((Nat.le_add_right _ _).trans hBL)
    · rw [hrval]
      exact (hcr₁ _).2.trans ((Nat.le_add_left _ _).trans hBL)
    · refine (congrArg List.length (hsch _ _ _)).trans_le ?_
      rw [PhaseAction.schOfLR, List.length_append, List.length_map, PhaseAction.length_schOf, length_pfx]
      calc A.codeCount (j + 1 + 1) + A.codeCount (j + 1 + 1) = 2 * A.codeCount (j + 1 + 1) := by ring
        _ ≤ 2 * (cc * (j + 1 + 1 + 1) ^ 3) := Nat.mul_le_mul_left _ (hcc _)
        _ ≤ 2 * cc * (N' + 1) ^ 3 := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)

/-- **The fold of the neutral comb as a program returns the value of its root** (Section 15) for one cap `K`, at
every word, class function and corners of the elementary laws, for passage coefficients with coordinate bounds
geometric in the length of the word, given the rank of the idempotent actual endomorphisms of neutral words: the cap
of the comb (`exists_combTreeKR_cap`) at the level `(q + 1)(k + 1)` of the prefix, for `|A.nw U| ≤ q |U|`. -/
theorem exists_combFoldPN_run_of_laws (hA : A.Laws) (hN : N.Laws) (hNR : NR.LawsR)
    (hρ : (neutralRep C).Laws C fun _ => True) (hnw : ∀ b, A.nw [b] ≠ []) (code : Cl → ℕ)
    (hcode : Function.Injective code) (hd : 0 < d) {dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax) {d' : ℕ}
    (hd' : ∀ x, V.spin x ≤ d') {Eπ Fπ γπ δπ : ℕ} (hEπ : 0 < Eπ) (hγπ : 0 < γπ)
    (hPi : ∀ (W : List (Fin V.pieces)) (b : Fin V.pieces) (k' g : Fin d),
      MatBound (recPres L) (Eπ * γπ ^ W.length) (Fπ * δπ ^ W.length) (Pi W b k' g))
    (hrank : ∀ {U : List (Fin V.pieces)}, C.LiveWord U →
      ∀ P : C.NMor U U, P.comp P = P → (atUnit (R.regAlgebra laws) P.1).rank = P.ω.rank * (R.leftMul C.comp).rank)
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) :
    ∃ K : ℕ, ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (Dn : ∀ k, C.NMor [] (pfx a k))
      {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K},
      ElemLawsR G letCut (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl Dn xs →
      (combFoldPN N NR Xs Pi K).run ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) =
        [(combTreeKR (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl (k + 1)).eval R.conj
          (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)] := by
  obtain ⟨Kf, cρ, kρ, Ko, eK, eV, cv, cr, cS, kS, cf, c₁, cS', kS', Kl, hB⟩ :=
    exists_combBoundsN N NR Xs Pi hA hN hNR hρ hnw code hcode hd hdmax hd' hEπ hγπ hPi hrank xs
  have hwm : ∀ b : Fin V.pieces, 1 ≤ ((neutralRep C).wm.w [b]).length := fun b =>
    List.length_pos_of_ne_nil (hnw b)
  obtain ⟨K, hK⟩ := exists_combTreeKR_cap (ρ := neutralRep C) (Rch := fun _ => True) (Cl := Cl) hdmax hd hwm
    Kf cρ kρ Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl
  obtain ⟨qw, hqw⟩ := A.exists_length_nw_le
  refine ⟨K * (qw + 1) ^ K + K, fun a cl k Dn G letCut Λ => ?_⟩
  refine combFoldPN_run N NR Xs Pi hA hN hNR hρ hnw code hcode a cl k _ fun x hx => ?_
  have hlev : (neutralRep C).level (pfx a (k + 1)) ≤ (qw + 1) * (k + 1) := by
    have h := hqw (pfx a (k + 1))
    rw [length_pfx] at h
    calc (neutralRep C).level (pfx a (k + 1)) = (A.nw (pfx a (k + 1))).length + (k + 1) := by
          rw [ElemRep.level, length_pfx]
          rfl
      _ ≤ qw * (k + 1) + (k + 1) := Nat.add_le_add_right h _
      _ = (qw + 1) * (k + 1) := by ring
  have hk : k + 1 ≤ (qw + 1) * (k + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos qw)
  have hN' : (qw + 1) * (k + 1) + 1 ≤ (qw + 1) * (k + 2) := by
    rw [show (qw + 1) * (k + 2) = (qw + 1) * (k + 1) + (qw + 1) by ring]
    exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le qw)) _
  calc _ ≤ K * ((qw + 1) * (k + 1) + 1) ^ K := hK _ a cl Dn xs Λ (hB a cl Dn Λ) _ k hlev hk x hx
    _ ≤ K * ((qw + 1) * (k + 2)) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN' _)
    _ = K * (qw + 1) ^ K * (k + 2) ^ K := by rw [mul_pow, mul_assoc]
    _ ≤ (K * (qw + 1) ^ K + K) * (k + 2) ^ (K * (qw + 1) ^ K + K) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))

end Bounds

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
