module

public import SymPlGH.Evaluation.Odd.Record.ChainHeightsAt
public import SymPlGH.Evaluation.Odd.Record.CombFoldProgramAt
public import SymPlGH.Evaluation.Odd.Record.KeyLevelsAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerBoundsAt
public import SymPlGH.Evaluation.Odd.Record.CombStaticBounds
public import SymPlGH.Evaluation.Odd.Record.OpenEndAt

/-!
# The bounds of the comb of the static data at a member of a family

See Section 15.

The static data of the combs over words read at the member `i₀` of a family (`combStaticAt`) has the bounds
`CombBoundsAt` of the cap of the fold of the comb, with constants independent of the word, the class function, the
label list of at most one label, the length and the corners (`PhaseWire.exists_combBoundsAt`), when the passage
coefficients have coordinate bounds geometric in the length of the word:

* the keys of the comb of a word `W` at a member, along which the transport from the member is defined, are keys of the
  level `|W| + 1`, the number of leaves of the comb (`PhaseWire.keyBounded_combKeysAt`), `codeCount |W|` of them; so are
  the actions of the class three-cycles of `W`, test keys of the comb (`PhaseWire.combKeysAt_tests`), which bound the
  corners (`PhaseComp.exists_corner_bound`) and the families of the comb (`PhaseWire.famBounded_combTreeK`);
* the actions of the flagged members of the chain are operators of the cubic budget (`exists_zN_opBoundedAt`), and so
  are the candidates `A_{y ⊗ x_g}` (`exists_sAct_sTen_boundAt`), the passage coefficients (geometric bounds are key
  bounds, `keyBounded_of_geom`) and the products of the right-linear actions of the flagged members with them; their
  keys have entries of size `O((ℓ + 1)³)` on the bounded right-linear families of the comb (`keyEntries_mkey`,
  `keyEntries_hatKey`, `blocksOfC_mkey_mul_hatKey`);
* the vectors of the comb are those of the track of the comb of the word (`exists_opBounded_combVops`), at most
  `1 + |R|²` of them;
* the values of the letters, their labels and their records range over finite sets, up to the vector tables of the
  first letter, which are those of one bounded family at boundedly many bounded vectors
  (`PhaseFamily.exists_combFvalAt_size`, `PhaseFamily.exists_combRvalAt_size`).

With the cap of the comb (`PhaseWire.exists_combTreeK_capAt`) the fold of the comb as a program returns the value of its
root for one cap `K` (`PhaseWire.exists_combFoldPAt_run_of_laws`).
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

/-! ## The number of schemes of a join -/

namespace PhaseAction

variable {V : VerShared R laws} {A : PhaseAction V}

/-- **The schemes of a join of nodes of `nl` and `nr` positions number `codeCount (nl + nr)`**, one for each key of the
join. -/
theorem length_schOf (nl nr : ℕ) : (A.schOf nl nr).length = A.codeCount (nl + nr) := by
  simp only [schOf, List.length_append, List.length_singleton, length_boxList, codeCount]

end PhaseAction

/-! ## The values of the letters -/

namespace PhaseFamily

open VerificationData (famBounded_one_of valXBits_size_eq)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (MatBound exists_coordinateBound_fintype exists_bound_of_fintype
  vtabSize_le_level)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K)
  {M : ℕ} (eι : F.ι ≃ Fin M)

include eι in
/-- **One coordinate bound of the families of all labels at the corners of the pieces at all members**: the members
and the pieces are finitely many. -/
theorem exists_leafAllFamAt_bound : ∃ D B : ℕ, 0 < D ∧ ∀ (j : F.ι) (b : Fin V.pieces)
    (s : Fin (V.leafAllLabels [b]).length),
    MatBound (recPres L) D B (PhaseComp.labelFamily [b] ((F.F j).pieceClassCorner [b]) (V.leafAllLabels [b]) s) := by
  classical
  have : Fintype F.ι := Fintype.ofEquiv (Fin M) eι.symm
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : (Σ jb : F.ι × Fin V.pieces, Fin (V.leafAllLabels [jb.2]).length ×
        (R.Reg × WordIdx R.letterDim ([jb.2].map V.base)) × (R.Reg × Unit)) =>
      PhaseComp.labelFamily [x.1.2] ((F.F x.1.1).pieceClassCorner [x.1.2]) (V.leafAllLabels [x.1.2]) x.2.1 x.2.2.1
        x.2.2.2
  exact ⟨D, B, hD, fun j b s => ⟨hD, fun p q => h ⟨(j, b), s, p, q⟩⟩⟩

include eι in
/-- **The values of the letters as right children have one size bound**, their records too: they range over the
finitely many members and pieces. -/
theorem exists_combRvalAt_size : ∃ c : ℕ, ∀ (j : F.ι) (b : Fin V.pieces),
    (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size
      (combRvalAt Wa F Xs Pi j b) ≤ c ∧
    (CombExt.combEBits (recPres L)).size (combRvalAt Wa F Xs Pi j b).2 ≤ c := by
  have : Fintype F.ι := Fintype.ofEquiv (Fin M) eι.symm
  obtain ⟨c, hc⟩ := exists_bound_of_fintype fun jb : F.ι × Fin V.pieces =>
    (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size
      (combRvalAt Wa F Xs Pi jb.1 jb.2) +
    (CombExt.combEBits (recPres L)).size (combRvalAt Wa F Xs Pi jb.1 jb.2).2
  exact ⟨c, fun j b => ⟨(Nat.le_add_right _ _).trans (hc (j, b)), (Nat.le_add_left _ _).trans (hc (j, b))⟩⟩

include eι in
/-- **The values of the first letter have one size bound** for all label lists of at most one label and all lengths,
their records too: the tables, the labels and the record range over the finitely many pieces, and the vector tables are
those of one bounded family at boundedly many bounded vectors (`vtabSize_le_level`). -/
theorem exists_combFvalAt_size (i₀ : F.ι) {dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax) :
    ∃ c : ℕ, ∀ labs : List (List (ℕ × ℕ)), labs.length ≤ 1 → ∀ (N : ℕ) (b : Fin V.pieces),
      (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size
        (combFvalAt Wa F Xs Pi labs N i₀ b) ≤ c ∧
      (CombExt.combEBits (recPres L)).size (combFvalAt Wa F Xs Pi labs N i₀ b).2 ≤ c := by
  obtain ⟨T₀, hT₀⟩ := exists_bound_of_fintype fun b : Fin V.pieces =>
    (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
      (recPres L).bitEncoding))))).size (combFvalAt Wa F Xs Pi [] 0 i₀ b).1.1
  obtain ⟨L₀, hL₀⟩ := exists_bound_of_fintype fun b : Fin V.pieces => labelsBits.size (V.leafAllLabels [b])
  obtain ⟨E₀, hE₀⟩ := exists_bound_of_fintype fun b : Fin V.pieces =>
    (CombExt.combEBits (recPres L)).size (combFvalAt Wa F Xs Pi [] 0 i₀ b).2
  obtain ⟨nA, hnA⟩ := exists_bound_of_fintype fun b : Fin V.pieces => (V.leafAllLabels [b]).length
  obtain ⟨Dl, Bl, hDl, hl⟩ := exists_leafAllFamAt_bound F eι
  obtain ⟨Kv₀, hKv₀⟩ := V.exists_opBounded_combVops hdmax
  obtain ⟨K2, hK2⟩ := vtabSize_le_level (L := L) (R := R) hdmax (Dl + Bl) (8 * Kv₀)
    (1 + Fintype.card R.Reg * Fintype.card R.Reg) nA 0
  refine ⟨4 * T₀ + 4 * (K2 * (1 + 1) ^ K2) + 2 * L₀ + 5 + E₀, fun labs hlabs N b => ?_⟩
  have h2 := hK2 1 1 ([b].map V.base) _
    (PhaseComp.labelFamily [b] ((F.F i₀).pieceClassCorner [b]) (V.leafAllLabels [b])) (V.combVops labs N [b])
    (by simp) le_rfl (by simpa using hnA b) (famBounded_one_of hDl le_rfl (hl i₀ b))
    (fun v hv => (hKv₀ labs hlabs N [b] v hv).succ_level) (V.length_combVops_le labs hlabs N [b])
  have h4 : (CombExt.combEBits (recPres L)).size (combFvalAt Wa F Xs Pi labs N i₀ b).2 ≤ E₀ := hE₀ b
  have h4' : (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces).bits.size
      (combFvalAt Wa F Xs Pi labs N i₀ b).2 ≤ E₀ := hE₀ b
  have hsz := valXBits_size_eq (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)
    (combFvalAt Wa F Xs Pi labs N i₀ b)
  have h1 : (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
      (recPres L).bitEncoding))))).size (combFvalAt Wa F Xs Pi labs N i₀ b).1.1 ≤ T₀ := hT₀ b
  have h3 : labelsBits.size (combFvalAt Wa F Xs Pi labs N i₀ b).1.2.2 ≤ L₀ := hL₀ b
  have h2' : (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
      (recPres L).bitEncoding)))).size (combFvalAt Wa F Xs Pi labs N i₀ b).1.2.1 ≤ K2 * (1 + 1) ^ K2 := h2
  refine ⟨?_, h4.trans (by omega)⟩
  omega

/-! ## The static bounds of the comb -/

variable {F} {i₀ : F.ι} {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The comb is within the static bounds** when its first letter, its right letters and its schemes are. -/
theorem staticOK_combTreeK (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) {BS BL : ℕ}
    (hf : (CombExt.combEBits (recPres L)).size (St.fval (a 0) (cl 0)).2 ≤ BL)
    (hr : ∀ j, (CombExt.combEBits (recPres L)).size
      (St.rval (St.jOf (pfx a (j + 1))) (a (j + 1)) (cl (j + 1))).2 ≤ BL)
    (n : ℕ) (hs : ∀ j < n, (St.sch (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2))).length ≤ BS) :
    ∀ k ≤ n, CombExt.StaticOK (recPres L) R.conj (Fintype.card R.Reg) d V.pieces BS BL (combTreeK St a cl (k + 1))
  | 0, _ => hf
  | k + 1, hk => ⟨hs k (by omega), staticOK_combTreeK St a cl hf hr n hs k (by omega), hr k⟩

end PhaseFamily

/-! ## The keys of the comb at a member -/

namespace PhaseWire

open VerificationData (famBounded_one_of length_sel₁_le)
open VerShared (leafAllLabels_entries)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (MatBound KeyBounded OpBounded FamBounded KeyEntries famConst
  heightBase entryConst hatConst vecConst keyEntries_mkey keyEntries_hatKey blocksOfC_mkey_mul_hatKey keyBounded_of_geom
  exists_coordinateBound_fintype vecEntry_size_le_level sDen sNum card_wordIdx_le pow_le_two_pow_mul mul_le_two_pow_add
  matBound_zero)

variable {V : VerShared R laws} {A : PhaseAction V} {Wa : PhaseWire A} {F : PhaseFamily A}

/-- **The keys of the comb of a word at a member are keys of the level of its number of leaves**
(Theorem 15.20 and Lemma 15.17), one more than its length, when the transport from the member is defined along the word
(`keysAt_bounded_of_leaf`). -/
theorem keyBounded_combKeysAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {D₀ B₀ T : ℕ}
    (hD₀ : 0 < D₀) (hT : Fintype.card R.Reg * A.winBound ≤ T) (hT1 : A.winBound ≤ T) (hT2 : 1 ≤ T)
    (hleaf : ∀ (i : F.ι) (U : List (Fin V.pieces)), U.length ≤ 1 → ∀ K ∈ Wa.keysAt F i (.leaf U),
      MatBound (recPres L) D₀ B₀ K)
    (i : F.ι) (W : List (Fin V.pieces)) (hsome : (F.trm i W).isSome) :
    ∀ X ∈ Wa.combKeysAt F i W, KeyBounded D₀ B₀ T (W.length + 1) X := by
  have h := keysAt_bounded_of_leaf hA hF hW hC hD₀ hT hT1 hT2 hleaf (ITree.combTree W) i
    (ITree.smallLeaves_combTree W) (by rw [ITree.word_combTree]; exact hsome)
  rw [ITree.leaves_length_combTree] at h
  exact VerShared.keyBounded_castOps (ITree.word_combTree W) _ h

/-- The exponent of the budget of a candidate `A_{y ⊗ x_g}` over the budget `Kz` of `A_y` at the level `k + 1`, with
the factor `c^{k + 2}` of the denominator and `c^{2 (k + 2)}` of the numerator, `s = size c`. -/
theorem cand_exp_le {Kz s Kc k : ℕ} (h : Kz + 2 * s ≤ Kc) :
    Kz * (k + 1 + 1) ^ 3 + s * (2 * (k + 2)) ≤ Kc * (k + 2 + 1) ^ 3 := by
  have h1 : (k + 1 + 1) ^ 3 ≤ (k + 2 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : k + 2 ≤ (k + 2 + 1) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  calc Kz * (k + 1 + 1) ^ 3 + s * (2 * (k + 2)) ≤ Kz * (k + 2 + 1) ^ 3 + 2 * s * (k + 2 + 1) ^ 3 := by
        refine Nat.add_le_add (Nat.mul_le_mul_left _ h1) ?_
        calc s * (2 * (k + 2)) = 2 * s * (k + 2) := by ring
          _ ≤ 2 * s * (k + 2 + 1) ^ 3 := Nat.mul_le_mul_left _ h2
    _ = (Kz + 2 * s) * (k + 2 + 1) ^ 3 := by ring
    _ ≤ Kc * (k + 2 + 1) ^ 3 := Nat.mul_le_mul_right _ h

/-! ## The bounds of the comb at a member -/

section Bounds

variable (Wa F) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K)
  {M : ℕ} (eι : F.ι ≃ Fin M) (i₀ : F.ι) {Cl : Type} [Fintype Cl] [DecidableEq Cl]

include eι in
/-- **The static data of the combs at a member has the bounds of the cap of the comb** (Lemma 15.24
with its proof, Theorem 15.20) with constants independent of the word, the class function, the label list of at most
one label, the length and the corners, for passage coefficients with coordinate bounds geometric in the length of the
word: the families of the joins at the levels of the prefixes (`famBounded_combTreeK`), the static keys of the level
of the comb (`keyBounded_combKeysAt`), `codeCount` of them; the candidates, the passage coefficients and the derived
keys of one cubic budget, through the corner bound (`PhaseComp.exists_corner_bound`), the actions of the flagged
members (`exists_zN_opBoundedAt`), the candidate bound (`exists_sAct_sTen_boundAt`) and the right-linearity of the
actions of open-end elements (OE1); the vectors of the track of the comb; the letters over finitely many members and
pieces. -/
theorem exists_combBoundsAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) (hAL : ∀ i, (F.F i).ActionLaws) (hO : Wa.OpenEndLaws F i₀) (code : Cl → ℕ)
    (hcode : Function.Injective code) (hd : 0 < d) {dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax)
    {Eπ Fπ γπ δπ : ℕ} (hEπ : 0 < Eπ) (hγπ : 0 < γπ)
    (hPi : ∀ (W : List (Fin V.pieces)) (b : Fin V.pieces) (k' g : Fin d),
      MatBound (recPres L) (Eπ * γπ ^ W.length) (Fπ * δπ ^ W.length) (Pi W b k' g))
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) :
    ∃ Kf Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl : ℕ, ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (N : ℕ)
      (labs : List (List (ℕ × ℕ))), labs.length ≤ 1 → ∀ Dn : ∀ k, (F.F i₀).NMor [] (pfx a k),
      ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs N i₀ code hcode) a cl Dn xs →
      CombBoundsAt Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs N i₀ code hcode) a cl Dn xs
        Kf Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl := by
  classical
  -- the keys of the leaves and the windows
  obtain ⟨D₀, B₀, hD₀, hleaf⟩ := exists_leafKeysAt_bound Wa F eι
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = Fintype.card R.Reg * A.winBound + A.winBound + 1 := ⟨_, rfl⟩
  have hT : Fintype.card R.Reg * A.winBound ≤ T := by omega
  have hT1 : A.winBound ≤ T := by omega
  have hT2 : 1 ≤ T := by omega
  -- the corners and the families of the letters
  obtain ⟨Kq, hKq⟩ := PhaseComp.exists_corner_bound (C := F.F i₀) hA (hAL i₀) Cl (D₀ := D₀) (B₀ := B₀) (T := T)
    hdmax
  obtain ⟨Dl, Bl, hDl, hl⟩ := PhaseFamily.exists_leafAllFamAt_bound F eι
  obtain ⟨Kf₀, hKf₀⟩ : ∃ Kf₀ : ℕ, Kf₀ = famConst L R D₀ B₀ T dmax + Dl + Bl := ⟨_, rfl⟩
  -- the actions of the letter families
  obtain ⟨Dv, Bv, hDv, hXv⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : (Σ b : Fin V.pieces, Fin d × WordIdx R.letterDim ([b].map V.base) ×
        (R.Reg × WordIdx R.letterDim ([b].map V.base))) =>
      (Xs x.1 x.2.1 *ᵥ RightLinVec.unitVec x.2.2.1) x.2.2.2
  obtain ⟨Dx, Bx, hDx, hXm⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : (Σ b : Fin V.pieces, Fin d × (R.Reg × WordIdx R.letterDim ([b].map V.base)) ×
        (R.Reg × WordIdx R.letterDim ([b].map V.base))) =>
      Xs x.1 x.2.1 x.2.2.1 x.2.2.2
  -- the actions of the flagged members and the candidates
  obtain ⟨Kz, hKz⟩ := exists_zN_opBoundedAt (Wa := Wa) (F := F) (i₀ := i₀) (Cl := Cl) hd hEπ hγπ hDv
    (Fπ := Fπ) (δπ := δπ) (Bv := Bv) (Dx := Dx) (Bx := Bx) Kq
  obtain ⟨c, hc⟩ := exists_sAct_sTen_boundAt (Wa := Wa) (F := F) (i₀ := i₀) (Cl := Cl) (d := d) hEπ hγπ hDv
    (Fπ := Fπ) (δπ := δπ) (Bv := Bv)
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
  -- the vectors, the number of keys and the values of the letters
  obtain ⟨Kv₀, hKv₀⟩ := V.exists_opBounded_combVops hdmax
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ, ∀ n, A.codeCount n ≤ cc * (n + 1) ^ 3 := ⟨_, PhaseAction.codeCount_le⟩
  obtain ⟨cf₁, hcf₁⟩ := PhaseFamily.exists_combFvalAt_size Wa F Xs Pi eι i₀ hdmax
  obtain ⟨cr₁, hcr₁⟩ := PhaseFamily.exists_combRvalAt_size Wa F Xs Pi eι
  refine ⟨8 * Kf₀, 8 * (5 * Nat.size (heightBase L R D₀ B₀ T dmax)),
    entryConst L R dmax (8 * Kf₀) Kall + hatConst L R dmax (8 * Kf₀) Kall, vecConst L R dmax (8 * Kf₀) (8 * Kv₀),
    1 + Fintype.card R.Reg * Fintype.card R.Reg, Fintype.card R.Reg + dmax, cc, 3, d + 1, cf₁ + cr₁, cc, 3,
    cf₁ + cr₁, fun a cl N labs hlabs Dn Λ => ?_⟩
  generalize hSt : PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs N i₀ code hcode = St at Λ ⊢
  -- the fields of the static data
  have hops : ∀ W cls, St.ops W cls = Wa.combKeysAt F i₀ W := by
    subst hSt
    exact fun _ _ => rfl
  have hvops : ∀ W cls, St.vops W cls = V.combVops labs N W := by
    subst hSt
    exact fun _ _ => rfl
  have hfval : ∀ b c', St.fval b c' = PhaseFamily.combFvalAt Wa F Xs Pi labs N i₀ b := by
    subst hSt
    exact fun _ _ => rfl
  have hrval : ∀ j b c', St.rval j b c' = PhaseFamily.combRvalAt Wa F Xs Pi j b := by
    subst hSt
    exact fun _ _ _ => rfl
  have hsch : ∀ W b cls, St.sch W b cls = A.schOf W.length 1 := by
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
  have hXs' : ∀ (b : Fin V.pieces) (k' : Fin d) (j : WordIdx R.letterDim ([b].map V.base))
      (q : R.Reg × WordIdx R.letterDim ([b].map V.base)),
      (recPres L).CoordinateBound Dv Bv ((St.Xs b k' *ᵥ RightLinVec.unitVec j) q) := by
    subst hSt
    exact fun b k' j q => hXv ⟨b, k', j, q⟩
  have hXsM' : ∀ (b : Fin V.pieces) (k' : Fin d), MatBound (recPres L) Dx Bx (St.Xs b k') := by
    subst hSt
    exact fun b k' => ⟨hDx, fun p q => hXm ⟨b, k', p, q⟩⟩
  -- the keys of the combs of the prefixes along which the member reaches a member, among them the actions of the
  -- class three-cycles
  have hkeyP : ∀ k, (F.trm i₀ (pfx a k)).isSome →
      ∀ X ∈ Wa.combKeysAt F i₀ (pfx a k), KeyBounded D₀ B₀ T ((pfx a k).length + 1) X :=
    fun k hk => keyBounded_combKeysAt hA hF hW hC hD₀ hT hT1 hT2 hleaf i₀ (pfx a k) hk
  have htests := fun k (hk : (F.trm i₀ (pfx a k)).isSome) => combKeysAt_tests (Wa := Wa) hA hF hlive i₀ (pfx a k) hk
    (Λ.liveP k) (clsPfx cl a k) code hcode (clsPfx_refines cl a Λ.hcl k)
  -- the corner projections of the prefixes: through the tests where the member reaches a member, else zero
  have hq : ∀ k, ∃ D B : ℕ, MatBound (recPres L) D B (PhaseComp.stateMat (pfx a k) (Dn k)) ∧
      D ≤ 2 ^ (Kq * (k + 1) ^ 2) ∧ B ≤ 2 ^ (Kq * (k + 1) ^ 2) := by
    intro k
    cases hk : F.trm i₀ (pfx a k) with
    | none =>
      rw [PhaseComp.stateMat_eq_zero_of_readers hA (Dn k) (hF.trm_none i₀ _ hk)]
      exact ⟨1, 0, matBound_zero, Nat.one_le_two_pow, Nat.zero_le _⟩
    | some j =>
      have hk' : (F.trm i₀ (pfx a k)).isSome := by rw [hk]; rfl
      obtain ⟨ts, -, -, -, -, hts, -⟩ := htests k hk'
      have h := hKq (pfx a k) (clsPfx cl a k) (clsPfx_refines cl a Λ.hcl k) (Dn k) (Λ.liveP k) (Λ.hD k)
        (fun g hg => by
          obtain ⟨q, hq⟩ := hts g hg _ (PhaseComp.classCycleState_ω (pfx a k) (clsPfx cl a k)
            (clsPfx_refines cl a Λ.hcl k) (Λ.liveP k) hg)
          rw [hq]
          exact hkeyP k hk' _ (List.get_mem _ _))
      rw [length_pfx] at h
      exact h
  -- the families of the joins
  have hfam : ∀ k, FamBounded (8 * Kf₀) (k + 2)
      (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) (combEval St a cl (k + 2)).1.2.2) := by
    have hKf : famConst L R D₀ B₀ T dmax ≤ Kf₀ := by omega
    have h := famBounded_combTreeK Λ hd hdmax hKf
      (fun k hk g hg S hS => by
        obtain ⟨ts, -, -, -, -, hts, -⟩ := htests (k + 2) hk
        obtain ⟨q, hq⟩ := hts g hg S hS
        rw [hq]
        have h := hkeyP (k + 2) hk _ (List.get_mem (Wa.combKeysAt F i₀ (pfx a (k + 2))) (ts.get q))
        rw [length_pfx] at h
        exact h)
      (by
        -- the first letter: its corner is the corner of the piece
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
        have e1 : Dn 1 = (F.F i₀).pieceClassCorner [a 0] :=
          PhaseComp.eq_pieceClassCorner_single (b := a 0) (cl 0) (Dn 1) hD1
        rw [hfval, e1]
        exact (famBounded_one_of hDl (by omega) (hl i₀ (a 0))).level_mono (by norm_num))
      (fun k D₂ hD₂ => by
        -- a right letter: its corner is the corner of the piece at the member reached
        obtain rfl := PhaseComp.eq_pieceClassCorner_single (cl (k + 1)) D₂ hD₂
        rw [hrval]
        exact famBounded_one_of hDl (by omega) (hl _ (a (k + 1))))
    intro k
    exact (h (k + 1)).of_succ (ℓ := k + 2) (by omega)
  have hfr : ∀ k i, R.RightLinVec laws
      (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) (combEval St a cl (k + 2)).1.2.2 i) :=
    fun k i => PhaseComp.rightLinVec_stateMat_mul hA _ (rightLinVec_ambVec laws _ _)
  have hw : ∀ k, ((pfx a (k + 2)).map V.base).length = k + 2 := fun k => by rw [List.length_map, length_pfx]
  have hKc : Kz + 2 * Nat.size c ≤ Kall := by omega
  have hKpA : Kp ≤ Kall := by omega
  have hKdA : Kz + Kp + 4 * lam ≤ Kall := by omega
  refine ⟨hfam, fun k hs Y hY => ?_, fun k => ?_, fun k e g => ?_, fun k a' k' g => ?_, fun k c' a' k' g => ?_,
    fun k u hu j p q => ?_, fun k => ?_, fun ℓ hℓ p hp => ?_, fun j b c' ℓ hℓ p hp => ?_, ?_, ?_,
    fun j b c' => ?_, fun k N' hk => ?_⟩
  · -- the static keys of the joins
    rw [hops] at hY
    have h := keyBounded_combKeysAt hA hF hW hC hD₀ hT hT1 hT2 hleaf i₀ (pfx a (k + 2)) hs Y hY
    rw [length_pfx] at h
    exact (KeyBounded.op_bounded (R := R) (dmax := dmax) h le_rfl).succ_level
  · -- the number of the static keys
    rw [hops, length_combKeysAt, length_pfx]
    exact hcc (k + 2)
  · -- the candidate keys; at a node the member does not reach the family is empty
    cases hs : F.trm i₀ (pfx a (k + 2)) with
    | none => exact fun j => ((isEmpty_labels_of_trm_none Λ hd k hs).false j).elim
    | some j₀ =>
      have hs₁ : (F.trm i₀ (pfx a (k + 1))).isSome := by
        have hs₂ : (F.trm i₀ (pfx a (k + 1) ++ [a (k + 1)])).isSome := by
          rw [show pfx a (k + 1) ++ [a (k + 1)] = pfx a (k + 2) from rfl, hs]
          rfl
        rw [PhaseFamily.trm_left_of_isSome hF i₀ (pfx a (k + 1)) [a (k + 1)] hs₂]
        rfl
      obtain ⟨D, B, hm, hD, hB⟩ := hKz St a cl Dn xs Λ hPi' hXs' hXsM' hq (combEval St a cl (k + 1)).2.2.2 (k + 1) e
      obtain ⟨hy, hyc⟩ := isOE_zN Λ (combEval St a cl (k + 1)).2.2.2 (k + 1) e
      have hS := hc St a cl Dn xs Λ hPi' hXs' k g _ D B hs₁ hy hyc hm
      have hop : OpBounded Kall (k + 2) _ := ⟨_, _, hS,
        (mul_le_two_pow_add hD (pow_le_two_pow_mul hc')).trans (Nat.pow_le_pow_right (by norm_num)
          ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans (cand_exp_le hKc))),
        (mul_le_two_pow_add hB (pow_le_two_pow_mul hc')).trans (Nat.pow_le_pow_right (by norm_num)
          (cand_exp_le hKc))⟩
      exact (keyEntries_mkey hdmax (hw k) _ (hfam k) hop).mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · -- the hatted passage coefficients
    rw [hPiSt]
    exact (keyEntries_hatKey laws hdmax (hw k) _ (hfr k) (hfam k)
      (((hpiOp (pfx a (k + 2)) a' k' g).of_level_eq (length_pfx a (k + 2))).mono hKpA)).mono
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · -- the derived keys
    rw [hPiSt]
    have hz := hKz St a cl Dn xs Λ hPi' hXs' hXsM' hq (combEval St a cl (k + 2)).2.2.2 (k + 2) c'
    have hp := (hpiOp (pfx a (k + 2)) a' k' g).of_level_eq (length_pfx a (k + 2))
    have hk' : Fintype.card (R.Reg × WordIdx R.letterDim ((pfx a (k + 2)).map V.base)) ≤
        2 ^ (lam * (k + 2 + 1)) := by
      have := hcard ((pfx a (k + 2)).map V.base)
      rwa [List.length_map, length_pfx] at this
    have hZP := (hz.mul hp hk' hdim hsD hsN).mono hKdA
    have hZ := hO.olin_actO (pfx a (k + 2)) _ (isOE_zN Λ (combEval St a cl (k + 2)).2.2.2 (k + 2) c').1
    intro j j' t t'
    rw [blocksOfC_mkey_mul_hatKey laws _ (hfr k) hZ]
    exact (keyEntries_hatKey laws hdmax (hw k) _ (hfr k) (hfam k) hZP).mono
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) j j' t t'
  · -- the vectors
    rw [hvops] at hu
    have h := hKv₀ labs hlabs N (pfx a (k + 2)) u hu
    rw [length_pfx] at h
    exact vecEntry_size_le_level hdmax (hw k).le _ (hfam k) h.succ_level j p q
  · -- the number of the vectors
    rw [hvops]
    exact V.length_combVops_le labs hlabs N (pfx a (k + 2))
  · -- the labels of the first letter
    rw [hfval] at hℓ
    exact leafAllLabels_entries (V := V) (U := [a 0]) hdmax hℓ p hp
  · -- the labels of the right letters
    rw [hrval] at hℓ
    exact leafAllLabels_entries (V := V) (U := [b]) hdmax hℓ p hp
  · -- the flags of the first letter
    rw [hfval]
    show ((CombExt.opSel _ _).map Fin.val).length ≤ d + 1
    rw [List.length_map]
    exact (length_sel₁_le _).trans (by simp)
  · -- the size of the first letter
    rw [hfval]
    exact (hcf₁ labs hlabs N (a 0)).1.trans (Nat.le_add_right _ _)
  · -- the size of the right letters
    rw [hrval]
    exact (hcr₁ j b).1.trans (Nat.le_add_left _ _)
  · -- the static bounds
    have hBL : cf₁ + cr₁ ≤ (cf₁ + cr₁) * (N' + 1) ^ (cf₁ + cr₁) :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
    refine PhaseFamily.staticOK_combTreeK St a cl ?_ (fun j => ?_) k (fun j hj => ?_) k le_rfl
    · rw [hfval]
      exact (hcf₁ labs hlabs N (a 0)).2.trans ((Nat.le_add_right _ _).trans hBL)
    · rw [hrval]
      exact (hcr₁ _ _).2.trans ((Nat.le_add_left _ _).trans hBL)
    · refine (congrArg List.length (hsch _ _ _)).trans_le ?_
      rw [PhaseAction.length_schOf, length_pfx]
      calc A.codeCount (j + 1 + 1) ≤ cc * (j + 1 + 1 + 1) ^ 3 := hcc _
        _ ≤ cc * (N' + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)

/-- **The fold of the comb at a member as a program returns the value of its root** (Lemma 15.24 with its proof,
Theorem 15.20): one cap `K` serves every word of pieces, every class function, every label list of at most one label
and every family of corners with the element laws along the comb (`ElemLaws`), the bounds of the static data holding
for all of them (`exists_combBoundsAt`, `exists_combTreeK_capAt`); the transport from `i₀` is defined along every
nonempty prefix (`ElemLaws.trm`). -/
theorem exists_combFoldPAt_run_of_laws (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) (hAL : ∀ i, (F.F i).ActionLaws) (hO : Wa.OpenEndLaws F i₀) (code : Cl → ℕ)
    (hcode : Function.Injective code) (hd : 0 < d) {dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax)
    {Eπ Fπ γπ δπ : ℕ} (hEπ : 0 < Eπ) (hγπ : 0 < γπ)
    (hPi : ∀ (W : List (Fin V.pieces)) (b : Fin V.pieces) (k' g : Fin d),
      MatBound (recPres L) (Eπ * γπ ^ W.length) (Fπ * δπ ^ W.length) (Pi W b k' g))
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) {d' : ℕ} (hd' : ∀ x, V.spin x ≤ d') :
    ∃ K : ℕ, ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (labs : List (List (ℕ × ℕ))), labs.length ≤ 1 →
      ∀ Dn : ∀ k, (F.F i₀).NMor [] (pfx a k),
      ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl Dn
        xs →
      (PhaseFamily.combFoldPAt Wa F Xs Pi eι i₀ K).run
          (((List.range (k + 1)).map fun i => ((a i).val, code (cl i))), labs) =
        [(PhaseFamily.combTreeK
          (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl (k + 1)).eval
            R.conj (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)] := by
  obtain ⟨Kf, Ko, eK, eV, cv, cr, cS, kS, cf, c₁, cS', kS', Kl, hB⟩ :=
    exists_combBoundsAt Wa F Xs Pi eι i₀ hA hF hW hC hlive hAL hO code hcode hd hdmax hEπ hγπ hPi xs
  obtain ⟨K, hK⟩ := exists_combTreeK_capAt (Wa := Wa) (F := F) (i₀ := i₀) (Cl := Cl) hd' hdmax hd xs
    Kf Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl
  refine ⟨K, fun a cl k labs hl Dn Λ => ?_⟩
  exact PhaseFamily.combFoldPAt_run Wa F Xs Pi eι i₀ hA hF hW hC hlive hAL code hcode a cl k labs hl K
    (fun x hx => hK _ a cl Dn Λ (hB a cl (k + 1) labs hl Dn Λ) (k + 1) k le_rfl x hx)

end Bounds

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
