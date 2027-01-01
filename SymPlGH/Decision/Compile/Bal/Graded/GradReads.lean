module

public import SymPlGH.Decision.Compile.Bal.Graded.BrReads
public import SymPlGH.Decision.Compile.Bal.Graded.BrFlat
public import SymPlGH.Decision.Compile.Bal.Graded.GradForms
public import SymPlGH.Decision.Spaces.Graded.GDec

/-!
# The forms of the grading part read given graded data

Section 43 (equalities of actual matrices are checked in these conventions) and Section 44. The
forms of `Checks` and `GradForms` (strands, wraps, rules, steps, reductions, words of input letters, cuts of the
bridges) read the maps of **given** graded data in any flat reading with the facts of the model on the letter table
(`ModelTab`): a family of grading letters, rules, input letters, bridges and the alphabet of the concrete category,
whose objects are read as the codes of the entries of a grading part and whose listed maps are read by its slot
forms.

* `WordRd`: the letters of the alphabet read as single codes; every word is read by the codes of its leaves
  (`WordRd.ol_real`).
* Summands of presentations are read up to a scalar of a submonoid `S` of the reals (`RdIn`): `S = ⊥` for exact
  readings, the positive reals (`RdS`) for presentations with weights, whose slots hold the weighted presenting maps
  `√w_i j_i`. The scalars multiply along products of presentations.
* `LetRd`: a family of grading letters read by the letter entries (Section 44): the strands of strings
  (`LetRd.rd_strand`), the presented wraps of right-nested words (`rd_wpj`) and of presented objects along strings
  (`LetRd.rd_wrS`), the regrouping (`rd_splitE`), the slide (`rd_slideT`), the bent map (`rd_bendT`), the
  presentation of `V V̄` (`rd_pvT`), unbending (`rd_ubT`), the slide of a wrap (`rd_wrapOT`) and the normal shape
  of a product (`rd_sigmaNT`).
* `RuleRd`: rules read by the rule entries (Section 44): the map at an object read by one code
  (`RuleRd.rd_nT`), the object of a step (`rd_stepObj`), the map of a step (`rd_stepMapT`), the map and the flat
  presentation of the object of a reduction (`rd_pathT`), and the conjugate of a map by two reductions
  (`rd_conjT`).
* `InRd`: input letters read by the answer entries (Section 44): the string of a word of input letters
  (`InRd.nstr_inWord`), the letter list of its presented object (`InRd.ol_nobj`), its normal shape (`rd_nmapT`) and
  the summands of the flat presentation of its object (`rd_noJ`).
* `BrgRd`: bridges read by the bridge entries (Section 44): the readings of the letters of the original problem and of
  the objects `L`, the joining (`rd_appLT`), the insertion of `a_j` at a join (`rd_insT`), all inner insertions
  (`rd_JT`), the blocks (`rd_tildeLT`, `rd_tildeT`), the right-nested words read through their letters
  (`rd_phiWC`, `rd_listcT`) and the insertion at the two ends (`rd_ambGT`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Graded

namespace GradRd

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC PObj

universe u v

-- The arrows of a category are read through `Category.toCategoryStruct`, as in the files of the forms.
attribute [-instance] CategoryTheory.catToReflQuiver

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-! ### Reading up to a scalar -/

/-- The positive reals, the scalars of the weighted presenting maps `√w_i j_i`. -/
def posSub : Submonoid ℝ where
  carrier := {c | 0 < c}
  mul_mem' {a b} ha hb := show 0 < a * b from mul_pos (show 0 < a from ha) (show 0 < b from hb)
  one_mem' := show (0 : ℝ) < 1 from one_pos

/-- A real number lies in `posSub` exactly when it is positive. -/
theorem mem_posSub {c : ℝ} : c ∈ posSub ↔ 0 < c :=
  ⟨fun h => show 0 < c from h, fun h => show c ∈ ({c | 0 < c} : Set ℝ) from h⟩

/-- **A map read up to a scalar of `S` by a listed form**: some form of the list reads `c • φ` with `c ∈ S`. -/
def RdIn (S : Submonoid ℝ) (r : FlatCat d) (mat : ℕ → FM) (rows cols : ℕ → ℕ) (L : List TM) {X Y : C}
    (φ : X ⟶ Y) : Prop :=
  ∃ t ∈ L, ∃ c ∈ S, Reads r mat rows cols t ((c : ℂ) • φ)

/-- **A map read up to a positive scalar by a listed form**: some form of the list reads `c • φ`, `c > 0`. The
summands of presentations are read this way, so that a presentation with weights is read through the weighted
presenting maps `√w_i j_i` of its slots (with `c = 1` at weight one). -/
abbrev RdS (r : FlatCat d) (mat : ℕ → FM) (rows cols : ℕ → ℕ) (L : List TM) {X Y : C} (φ : X ⟶ Y) : Prop :=
  RdIn posSub r mat rows cols L φ

section Scal

variable {S : Submonoid ℝ} {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {L : List TM}

/-- A map read by a listed form is read by the list. -/
theorem RdIn.of_reads {X Y : C} {φ : X ⟶ Y} {t : TM} (ht : t ∈ L) (h : Reads r mat rows cols t φ) :
    RdIn S r mat rows cols L φ :=
  ⟨t, ht, 1, S.one_mem, by simpa using h⟩

/-- A map read by some form in the list `L` is read within `L`. -/
theorem RdIn.of_ex {X Y : C} {φ : X ⟶ Y} (h : ∃ t ∈ L, Reads r mat rows cols t φ) : RdIn S r mat rows cols L φ := by
  obtain ⟨t, ht, hr⟩ := h
  exact RdIn.of_reads ht hr

/-- A map read by a listed form is read by the list in the span sense. -/
theorem RdS.of_reads {X Y : C} {φ : X ⟶ Y} {t : TM} (ht : t ∈ L) (h : Reads r mat rows cols t φ) :
    RdS r mat rows cols L φ :=
  RdIn.of_reads ht h

/-- Reading within a list up to scalars in `S` gives reading up to scalars in every larger
    submonoid. -/
theorem RdIn.mono {S' : Submonoid ℝ} (hS : S ≤ S') {X Y : C} {φ : X ⟶ Y} (h : RdIn S r mat rows cols L φ) :
    RdIn S' r mat rows cols L φ := by
  obtain ⟨t, ht, c, hc, hr⟩ := h
  exact ⟨t, ht, c, hS hc, hr⟩

/-- Reading within a list up to the trivial submonoid is reading by some listed form. -/
theorem RdIn.exact {X Y : C} {φ : X ⟶ Y} (h : RdIn ⊥ r mat rows cols L φ) :
    ∃ t ∈ L, Reads r mat rows cols t φ := by
  obtain ⟨t, ht, c, hc, hr⟩ := h
  rw [Submonoid.mem_bot] at hc
  subst hc
  exact ⟨t, ht, by simpa using hr⟩

/-- The tensor of scalar multiples is the product of the scalars times the tensor. -/
theorem smul_tensorHom_smul {X Y X' Y' : C} (a b : ℂ) (f : X ⟶ Y) (g : X' ⟶ Y') :
    (a • f) ⊗ₘ (b • g) = (a * b) • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- The composite of scalar multiples is the product of the scalars times the composite. -/
theorem smul_comp_smul {X Y Z : C} (a b : ℂ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (a • f) ≫ (b • g) = (a * b) • (f ≫ g) := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]

end Scal

/-! ### The alphabet -/

/-- **The letters of the alphabet read as single codes** of the letter table (Section 43): the letter `x` is read
as the code `lc x`, at most `N`. -/
structure WordRd (r : FlatCat d) (N : ℕ) (R : κ → C) (D : Λ → C) (lc : Λ ⊕ κ → ℕ) : Prop where
  ol : ∀ x, r.ol (gl R D x) = [lc x]
  le : ∀ x, lc x ≤ N

section Word

variable {r : FlatCat d} {N : ℕ} {lc : Λ ⊕ κ → ℕ}

/-- The code list of the right-nested word of a nonempty list is the list of codes. -/
theorem wcode_rnest (lc : Λ ⊕ κ → ℕ) : ∀ l : List (Option (Λ ⊕ κ)), l ≠ [] →
    wcode lc (rnest l) = l.map (optCode lc)
  | [], h => absurd rfl h
  | [x], _ => by cases x <;> rfl
  | x :: y :: l, _ => by
    have ih := wcode_rnest lc (y :: l) (by simp)
    show wcode lc (leafO x) ++ wcode lc (rnest (y :: l)) = optCode lc x :: (y :: l).map (optCode lc)
    rw [ih]
    cases x <;> rfl

/-- The code list of a word is the list of codes of its leaves. -/
theorem wcode_leaves (lc : Λ ⊕ κ → ℕ) : ∀ X : Word (Λ ⊕ κ), wcode lc X = (leaves X).map (optCode lc)
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U W => by
    rw [wcode_tensor, wcode_leaves lc U, wcode_leaves lc W, leaves, List.map_append]

/-- **The letter list of the reading of a word**: the codes of its leaves, `0` at the empty leaves. -/
theorem WordRd.ol_real (hw : WordRd r N R D lc) (hu : r.u = 0) : ∀ X : Word (Λ ⊕ κ),
    r.ol (real (gl R D) X) = wcode lc X
  | .empty => by rw [real, r.ol_unit, hu]; rfl
  | .letter x => hw.ol x
  | .tensor U W => by rw [real, r.ol_tensor, WordRd.ol_real hw hu U, WordRd.ol_real hw hu W]; rfl

/-- When the unit has code `0`, the realization of every general word is good. -/
theorem WordRd.good_real (hw : WordRd r N R D lc) (hu : r.u = 0) (X : Word (Λ ⊕ κ)) :
    GoodOb r N (real (gl R D) X) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [hw.ol_real hu, wcode_leaves]
    simpa using leaves_ne X
  · rw [hw.ol_real hu, wcode_leaves] at hc
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 hc
    cases o with
    | none => exact Nat.zero_le _
    | some x => exact hw.le x

/-- The letter list of the reading of a leaf. -/
theorem WordRd.ol_leaf (hw : WordRd r N R D lc) (hu : r.u = 0) (x : Option (Λ ⊕ κ)) :
    r.ol (real (gl R D) (leafO x)) = [optCode lc x] :=
  (hw.ol_real hu (leafO x)).trans (by cases x <;> rfl)

/-- The letter list of the reading of a right-nested word of leaves. -/
theorem WordRd.ol_rnest (hw : WordRd r N R D lc) (hu : r.u = 0) {l : List (Option (Λ ⊕ κ))} (hl : l ≠ []) :
    r.ol (real (gl R D) (rnest l)) = l.map (optCode lc) := by
  rw [hw.ol_real hu, wcode_rnest lc l hl]


variable (r) in
/-- The identification `eP` between two strands at an object is trivial for the flat reading. -/
theorem triv_eP {L : Type} {W : L → C} {T : WordCat W d} (S S' : GStrand T) (X : C) :
    r.Triv (GStrand.eP S S' X) := by
  unfold GStrand.eP
  exact FlatCat.triv_comp (FlatCat.triv_assoc _ _ _) (triv_whiskerLeft _ (FlatCat.triv_comp
    (triv_whiskerLeft _ (triv_assocInv _ _ _)) (triv_assocInv _ _ _)))

end Word

/-! ### Generic forms -/

section Generic

variable {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ}

local notation "Rd" => Reads r mat rows cols

/-- **The mate form reads the mate** of a rule (`RuleD.mate`). -/
theorem rd_mateT (hV : ModelTab r mat rows cols V N) {τ : Type} {L : τ → C} {T : WordCat L d} (ru : RuleD T)
    (Ul U'l : StrandC) (BX : List ℕ) (tR : TM)
    (hU2 : r.ol ru.U.Vb = Ul.2.1) (hUev : Rd Ul.2.2.2 ru.U.ev)
    (hU'1 : r.ol ru.U'.V = U'l.1) (hU'2 : r.ol ru.U'.Vb = U'l.2.1) (hU'c : Rd U'l.2.2.1 ru.U'.c)
    (gU1 : GoodOb r N ru.U.V) (gU2 : GoodOb r N ru.U.Vb) (gU'1 : GoodOb r N ru.U'.V) (gU'2 : GoodOb r N ru.U'.Vb)
    (hB : r.ol ru.B.X = BX) (gB : GoodOb r N ru.B.X) (hR : Rd tR ru.R) :
    Rd (mateT V Ul U'l BX tR) ru.mate := by
  have hu := GoodOb.unit (N := N) hV.unit
  have hVB : r.ol (ru.U.Vb ⊗ ru.B.X) = Ul.2.1 ++ BX := by rw [r.ol_tensor, hU2, hB]
  have k1 := Reads.trho_i' hV (gU2.tensor gB) hVB
  have k2 := Reads.twl' hV (gU2.tensor gB) hVB hU'c (gU'1.tensor gU'2)
  have k3 := Reads.triv' hV ((gU2.tensor gB).tensor (gU'1.tensor gU'2))
    (l := Ul.2.1 ++ BX ++ U'l.1 ++ U'l.2.1) (by simp only [r.ol_tensor, hU2, hB, hU'1, hU'2, List.append_assoc])
    (FlatCat.triv_assoc (ru.U.Vb) (ru.B.X) (ru.U'.V ⊗ ru.U'.Vb))
  have k4i := Reads.triv' hV (gB.tensor (gU'1.tensor gU'2)) (l := BX ++ U'l.1 ++ U'l.2.1)
    (by simp only [r.ol_tensor, hB, hU'1, hU'2, List.append_assoc]) (triv_assocInv ru.B.X ru.U'.V ru.U'.Vb)
  have k4 := Reads.twl' hV gU2 hU2 (Reads.tcomp k4i (Reads.twr' hV (Reads.tadj hR) gU1 gU'2 hU'2))
    (gU1.tensor gU'2)
  have k4' := Reads.comp_triv k4 (triv_assocInv ru.U.Vb ru.U.V ru.U'.Vb)
  have k5 := Reads.twr' hV hUev hu gU'2 hU'2
  have k6 := Reads.tlam' hV gU'2 hU'2
  have k := Reads.tcomp (Reads.tcomp (Reads.tcomp (Reads.tcomp (Reads.tcomp k1 k2) k3) k4') k5) k6
  refine Reads.congr k ?_
  unfold RuleD.mate
  simp only [Category.assoc]

/-- **The form of the map with `B_r` bent to the input reads it** (`RuleD.N`). -/
theorem rd_nT (hV : ModelTab r mat rows cols V N) {τ : Type} {L : τ → C} {T : WordCat L d} (ru : RuleD T)
    (Ul U'l : StrandC) (BX : List ℕ) (tR : TM)
    (hU2 : r.ol ru.U.Vb = Ul.2.1) (hUev : Rd Ul.2.2.2 ru.U.ev)
    (hU'1 : r.ol ru.U'.V = U'l.1) (hU'2 : r.ol ru.U'.Vb = U'l.2.1) (hU'c : Rd U'l.2.2.1 ru.U'.c)
    (gU1 : GoodOb r N ru.U.V) (gU2 : GoodOb r N ru.U.Vb) (gU'1 : GoodOb r N ru.U'.V) (gU'2 : GoodOb r N ru.U'.Vb)
    (hB : r.ol ru.B.X = BX) (gB : GoodOb r N ru.B.X) (hR : Rd tR ru.R)
    {X : C} (gX : GoodOb r N X) {lX : List ℕ} (hX : r.ol X = lX) :
    Rd (nT V Ul U'l BX tR lX) (ru.N X) := by
  have hm := rd_mateT hV ru Ul U'l BX tR hU2 hUev hU'1 hU'2 hU'c gU1 gU2 gU'1 gU'2 hB gB hR
  have hXV : r.ol (X ⊗ ru.U.Vb) = lX ++ Ul.2.1 := by rw [r.ol_tensor, hX, hU2]
  have k1 := Reads.twr' hV (Reads.twr' hV hR (gB.tensor gU'1) (gX.tensor gU2) hXV)
    ((gB.tensor gU'1).tensor (gX.tensor gU2)) gB hB
  have k2 := Reads.triv' hV (((gB.tensor gU'1).tensor (gX.tensor gU2)).tensor gB)
    (l := BX ++ U'l.1 ++ lX ++ Ul.2.1 ++ BX) (by simp only [r.ol_tensor, hB, hU'1, hX, hU2, List.append_assoc])
    (FlatCat.triv_comp (FlatCat.triv_assoc _ _ _) (FlatCat.triv_assoc _ _ _))
  have k3i := Reads.triv' hV ((gX.tensor gU2).tensor gB) (l := lX ++ Ul.2.1 ++ BX)
    (by simp only [r.ol_tensor, hX, hU2, hB, List.append_assoc]) (FlatCat.triv_assoc X ru.U.Vb ru.B.X)
  have k3 := Reads.twl' hV gB hB (Reads.twl' hV gU'1 hU'1 (Reads.tcomp k3i (Reads.twl' hV gX hX hm gU'2))
    (gX.tensor gU'2)) (gU'1.tensor (gX.tensor gU'2))
  have k := Reads.tcomp (Reads.tcomp k1 k2) k3
  refine Reads.congr k ?_
  unfold RuleD.N
  simp only [Category.assoc]

/-- The projection `e = a a^†` of a bridge is read by its projection form when `a` is read by its slot form. -/
theorem rd_brgE_of {b : BrgC} {X : C} {a : 𝟙_ C ⟶ X} (ha : Rd (brgA b) a) : Rd (brgE b) (a ≫ d.adjoint a) :=
  Reads.tcomp ha (Reads.tadj ha)

/-- The projection of a bridge acting on the left of an object. -/
theorem rd_eLeft (hV : ModelTab r mat rows cols V N) {b : BrgC} {X : C} (gX : GoodOb r N X) {l : List ℕ}
    (hl : r.ol X = l) {I : C} {e : 𝟙_ C ⟶ I} {e' : I ⟶ 𝟙_ C} (he : Rd (brgE b) (e ≫ e')) :
    Rd (eLeft V b l) ((λ_ X).inv ≫ (e ≫ e') ▷ X ≫ (λ_ X).hom) := by
  have hu := GoodOb.unit (N := N) hV.unit
  exact Reads.congr (Reads.tcomp (Reads.tcomp (Reads.tlam_i' hV gX hl) (Reads.twr' hV he hu gX hl))
    (Reads.tlam' hV gX hl)) (Category.assoc _ _ _)

/-- The projection of a bridge acting on the right of an object. -/
theorem rd_eRight (hV : ModelTab r mat rows cols V N) {b : BrgC} {X : C} (gX : GoodOb r N X) {l : List ℕ}
    (hl : r.ol X = l) {I : C} {e : 𝟙_ C ⟶ I} {e' : I ⟶ 𝟙_ C} (he : Rd (brgE b) (e ≫ e')) :
    Rd (eRight V b l) ((ρ_ X).inv ≫ X ◁ (e ≫ e') ≫ (ρ_ X).hom) := by
  have hu := GoodOb.unit (N := N) hV.unit
  exact Reads.congr (Reads.tcomp (Reads.tcomp (Reads.trho_i' hV gX hl) (Reads.twl' hV gX hl he hu))
    (Reads.trho' hV gX hl)) (Category.assoc _ _ _)

/-- A sum of forms reading maps between the same objects reads the sum. -/
theorem Reads.sumT {k : ℕ} (hk : 0 < k) {X Y : C} {t : ℕ → TM} {φ : ℕ → (X ⟶ Y)}
    (h : ∀ i < k, Rd (t i) (φ i)) {lX lY : List ℕ} (hX : r.ol X = lX) (hY : r.ol Y = lY) :
    Rd (lX, lY, sumTerms ((List.range k).map fun i => (t i).2.2)) (∑ i ∈ Finset.range k, φ i) := by
  refine ⟨hX.symm, hY.symm, ?_⟩
  rw [r.read_sum]
  exact pushes_sumTerms hk fun i hi => ⟨(h i hi).2.2, r.boxed _⟩

end Generic

/-! ### One grading letter -/

section OneLetter

variable {S : Submonoid ℝ} {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ}
  {lc : Λ ⊕ κ → ℕ}

/-- **The presented wrap of a right-nested word** (Section 44, `WrapData.wp`) is read by `wpj` at the codes of its
leaves, for a grading letter whose objects are read as the codes of the entry, whose cup is read by the cup slot
and whose presentations of the wraps of the unit and of the letters are read in `jW`. -/
theorem rd_wpj (hV : ModelTab r mat rows cols V N) (hw : WordRd r N R D lc) (ℓ : GLetC) (gr : Grading d)
    (hs : r.ol gr.s = [lS ℓ]) (hsb : r.ol gr.sb = [lSb ℓ]) (hcode : lS ℓ ≤ N ∧ lSb ℓ ≤ N)
    (hcup : Reads r mat rows cols (cupT ℓ) gr.cup) (Wl : List WrapC) (li : ℕ)
    (W : WrapData (genWordCat d G) gr) (hW : W.Checks)
    (hU : ∀ u, RdIn S r mat rows cols (jW ℓ Wl li 0) (W.unit.j u))
    (hL : ∀ x u, RdIn S r mat rows cols (jW ℓ Wl li (lc x)) ((W.letter x).j u)) :
    ∀ l : List (Option (Λ ⊕ κ)), l ≠ [] → ∀ q,
      RdIn S r mat rows cols (wpj V ℓ Wl li (l.map (optCode lc))) ((W.wp hW (rnest l)).1.j q)
  | [], h, _ => absurd rfl h
  | [none], _, q => hU q
  | [some x], _, q => hL x q
  | x :: y :: l, _, q => by
    obtain ⟨t', ht', c', hc', ih⟩ := rd_wpj hV hw ℓ gr hs hsb hcode hcup Wl li W hW hU hL (y :: l) (by simp) q.2
    have leaf : ∀ o : Option (Λ ⊕ κ), ∀ q, RdIn S r mat rows cols (jW ℓ Wl li (optCode lc o))
        ((W.wp hW (leafO o)).1.j q) := by
      intro o; cases o with
      | none => exact hU
      | some z => exact hL z
    obtain ⟨t, ht, c, hc, hx⟩ := leaf x q.1
    have hu := hV.unit
    have gx := hw.good_real hu (leafO x)
    have gl := hw.good_real hu (rnest (y :: l))
    have hm := rd_muT hV ℓ gr hs hsb hcode hcup gx gl
    rw [hw.ol_leaf hu x, hw.ol_rnest hu (l := y :: l) (by simp)] at hm
    rw [List.map_cons, wpj_cons _ _ _ _ _ (by simp)]
    refine ⟨_, List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨t', ht', rfl⟩⟩, c * c', S.mul_mem hc hc', ?_⟩
    have hk := Reads.congr (Reads.ttens hV hx ih (hw.good_real hu _) (hw.good_real hu _))
      (smul_tensorHom_smul _ _ _ _)
    have hk2 := Reads.congr (Reads.tcomp (Reads.tadj hm) hk) (Linear.comp_smul _ _ _ _ _ _)
    exact Reads.congr hk2 (by rw [Complex.ofReal_mul]; rfl)

end OneLetter

/-! ### A family of grading letters -/

/-- **A given family of grading letters read by the entries of a grading part** (Section 44), in a flat
reading with the facts of the model on the letter table: the letters of the alphabet are read as single codes, the
objects `s`, `s̄` of the letter `a` as the codes of its entry `letOf lets (cl Φ a)`, its two cups by the cup slots,
and every summand of the presentations of the wraps of the unit and of the letters, up to a scalar of `S`, by a
listed form in `jW`. -/
structure LetRd (S : Submonoid ℝ) (r : FlatCat d) (mat : ℕ → FM) (rows cols : ℕ → ℕ) (V : LTab) (N : ℕ)
    (lc : Λ ⊕ κ → ℕ) (lets : List GLetC) (Wl : List WrapC) {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G) :
    Prop where
  tab : ModelTab r mat rows cols V N
  word : WordRd r N R D lc
  s : ∀ a, r.ol (ltr a).g.s = [lS (letOf lets (cl Φ a))]
  sb : ∀ a, r.ol (ltr a).g.sb = [lSb (letOf lets (cl Φ a))]
  code : ∀ a, lS (letOf lets (cl Φ a)) ≤ N ∧ lSb (letOf lets (cl Φ a)) ≤ N
  cup : ∀ a, Reads r mat rows cols (cupT (letOf lets (cl Φ a))) (ltr a).g.cup
  cupR : ∀ a, Reads r mat rows cols (cupRT (letOf lets (cl Φ a))) (ltr a).cupR
  unit : ∀ a u, RdIn S r mat rows cols (jW (letOf lets (cl Φ a)) Wl (letIdx lets (cl Φ a)) 0) ((ltr a).W.unit.j u)
  letter : ∀ a x u, RdIn S r mat rows cols (jW (letOf lets (cl Φ a)) Wl (letIdx lets (cl Φ a)) (lc x))
    (((ltr a).W.letter x).j u)

/-- **The presentation of `V V̄` of a strand through the right-nested wrap of the unit.** -/
def flatPv {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G) (x : List (GLetter Φ.n)) :
    Pres (genWordCat d G) ((Spaces.Graded.strS ltr x).V ⊗ (Spaces.Graded.strS ltr x).Vb) :=
  Pres.ofUnitary (flatW ltr x (ofWord _ .empty)).obj
    ((Spaces.Graded.strS ltr x).V ◁ (λ_ (Spaces.Graded.strS ltr x).Vb).inv)
    ((Spaces.Graded.strS ltr x).lu_u _) ((Spaces.Graded.strS ltr x).lu_u' _)

/-- The presentation of the string space of a string is equivalent to its flat presentation. -/
theorem flatPv_sim {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G) (x : List (GLetter Φ.n)) :
    PSim (Spaces.Graded.strS ltr x).pv.pres (flatPv ltr x) :=
  PSim.ofUnitary (flatW_sim ltr x (ofWord _ .empty)) _ _ _

namespace LetRd

variable {S : Submonoid ℝ} {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ}
  {lc : Λ ⊕ κ → ℕ} {lets : List GLetC} {Wl : List WrapC} {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G}
  (H : LetRd S r mat rows cols V N lc lets Wl ltr)
include H

local notation "Rd" => Reads r mat rows cols

/-- Readings up to a smaller submonoid of scalars are readings up to a larger one. -/
theorem mono {S' : Submonoid ℝ} (hS : S ≤ S') : LetRd S' r mat rows cols V N lc lets Wl ltr :=
  ⟨H.tab, H.word, H.s, H.sb, H.code, H.cup, H.cupR, fun a u => (H.unit a u).mono hS,
    fun a x u => (H.letter a x u).mono hS⟩

/-- The grading letter object of every graded letter is good. -/
theorem good_s (a : GLetter Φ.n) : GoodOb r N (ltr a).g.s :=
  GoodOb.of_ol (H.s a) (by simp) (by simpa using (H.code a).1)

/-- The conjugate grading letter object of every graded letter is good. -/
theorem good_sb (a : GLetter Φ.n) : GoodOb r N (ltr a).g.sb :=
  GoodOb.of_ol (H.sb a) (by simp) (by simpa using (H.code a).2)

/-- **The strand forms read the strand of a string** (Section 44): the letter lists, the cup and the evaluation. -/
theorem rd_strand : ∀ u : List (GLetter Φ.n),
    r.ol (Spaces.Graded.strS ltr u).V = (strandOf V lets (u.map (cl Φ))).1 ∧
    r.ol (Spaces.Graded.strS ltr u).Vb = (strandOf V lets (u.map (cl Φ))).2.1 ∧
    GoodOb r N (Spaces.Graded.strS ltr u).V ∧ GoodOb r N (Spaces.Graded.strS ltr u).Vb ∧
    Rd (strandOf V lets (u.map (cl Φ))).2.2.1 (Spaces.Graded.strS ltr u).c ∧
    Rd (strandOf V lets (u.map (cl Φ))).2.2.2 (Spaces.Graded.strS ltr u).ev
  | [] => by
    have hu := GoodOb.unit (N := N) H.tab.unit
    refine ⟨ol_unit_zero H.tab, ol_unit_zero H.tab, hu, hu, ?_, ?_⟩
    · exact Reads.tlam_i' H.tab hu (ol_unit_zero H.tab)
    · exact Reads.tlam' H.tab hu (ol_unit_zero H.tab)
  | a :: u => by
    obtain ⟨h1, h2, g1, g2, hc, hev⟩ := rd_strand u
    have hs := H.s a
    have hsb := H.sb a
    have gs := H.good_s a
    have gsb := H.good_sb a
    have hu := GoodOb.unit (N := N) H.tab.unit
    refine ⟨?_, ?_, gs.tensor g1, g2.tensor gsb, ?_, ?_⟩
    · show r.ol ((ltr a).g.s ⊗ (Spaces.Graded.strS ltr u).V) = _
      rw [r.ol_tensor, hs, h1]; rfl
    · show r.ol ((Spaces.Graded.strS ltr u).Vb ⊗ (ltr a).g.sb) = _
      rw [r.ol_tensor, hsb, h2]; rfl
    · -- the nested cup
      have k1 := Reads.tcomp (Reads.tlam_i' H.tab gsb hsb) (Reads.twr' H.tab hc (g1.tensor g2) gsb hsb)
      have k2 := Reads.tcomp (H.cupR a) (Reads.twl' H.tab gs hs k1 ((g1.tensor g2).tensor gsb))
      have k3 := Reads.tcomp k2 (Reads.triv' H.tab (gs.tensor ((g1.tensor g2).tensor gsb))
        (l := [lS (letOf lets (cl Φ a))] ++ (strandOf V lets (u.map (cl Φ))).1 ++
          ((strandOf V lets (u.map (cl Φ))).2.1 ++ [lSb (letOf lets (cl Φ a))]))
        (by simp only [r.ol_tensor, hs, h1, h2, hsb, List.append_assoc])
        (FlatCat.triv_comp (triv_whiskerLeft _ (FlatCat.triv_assoc _ _ _)) (triv_assocInv _ _ _)))
      refine Reads.congr k3 ?_
      simp only [Category.assoc]
      rfl
    · -- the nested evaluation
      have j1 := Reads.tcomp (Reads.tcomp (Reads.tassoc_i' H.tab gsb gs g1 hsb hs h1)
        (Reads.twr' H.tab (Reads.tadj (H.cup a)) hu g1 h1)) (Reads.tlam' H.tab g1 h1)
      have j2 := Reads.tcomp (Reads.tassoc' H.tab g2 gsb (gs.tensor g1) h2 hsb
        (by rw [r.ol_tensor, hs, h1])) (Reads.twl' H.tab g2 h2 j1 g1)
      have j3 := Reads.tcomp j2 hev
      refine Reads.congr j3 ?_
      simp only [Category.assoc]
      rfl

/-- The presented wrap of a right-nested word by the letter `a`. -/
theorem rd_wpj (a : GLetter Φ.n) : ∀ l : List (Option (Λ ⊕ κ)), l ≠ [] → ∀ q,
    RdIn S r mat rows cols (wpj V (letOf lets (cl Φ a)) Wl (letIdx lets (cl Φ a)) (l.map (optCode lc)))
      (((ltr a).W.wp (ltr a).hW (rnest l)).1.j q) :=
  GradRd.rd_wpj H.tab H.word (letOf lets (cl Φ a)) (ltr a).g (H.s a) (H.sb a) (H.code a) (H.cup a) Wl
    (letIdx lets (cl Φ a)) (ltr a).W (ltr a).hW (H.unit a) (H.letter a)

/-- **The wrap forms read the right-nested wraps** of a presented object along a string (Section 44). -/
theorem rd_wrS (Z : PObj (genWordCat d G)) (hZ : GoodOb r N Z.X) {LZ : List TM}
    (htZ : ∀ i, RdIn S r mat rows cols LZ (Z.j i)) : ∀ u : List (GLetter Φ.n),
    ∀ q, RdIn S r mat rows cols (wrS V lets Wl (u.map (cl Φ)) LZ) ((flatW ltr u Z).j q)
  | [], q => by
    have hu := GoodOb.unit (N := N) H.tab.unit
    obtain ⟨t, ht, c, hc, hr⟩ := htZ q
    refine ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, c, hc, ?_⟩
    have h1 := Reads.tlam' H.tab (hZ.tensor hu) (l := t.1 ++ [0])
      (by rw [r.ol_tensor, hr.1, ol_unit_zero H.tab])
    have h2 := Reads.trho' H.tab hZ hr.1.symm
    exact Reads.congr (Reads.tcomp (Reads.tcomp h1 h2) hr) (Linear.comp_smul _ _ _ _ _ _)
  | a :: u, q => by
    obtain ⟨B, hBm, c₁, hc₁, ihj⟩ := rd_wrS Z hZ htZ u q.1
    obtain ⟨h1, h2, g1, g2, -, -⟩ := H.rd_strand u
    have hs := H.s a
    have hsb := H.sb a
    have gs := H.good_s a
    have gsb := H.good_sb a
    -- the regrouping
    have hE := Reads.triv' H.tab ((gs.tensor g1).tensor (hZ.tensor (g2.tensor gsb)))
      (l := [lS (letOf lets (cl Φ a))] ++ B.1 ++ [lSb (letOf lets (cl Φ a))])
      (by rw [ihj.1]; simp only [r.ol_tensor, hs, hsb, List.append_assoc])
      (triv_eP r (GStrand.letter (ltr a)) (Spaces.Graded.strS ltr u) Z.X)
    -- the wrap of the inner presenting map moved to the right-nested word
    have hjn := Reads.congr (Reads.comp_triv ihj (triv_toNest r (gl R D) ((flatW ltr u Z).P q.1)))
      (Linear.smul_comp _ _ _ _ _ _)
    have hF := Reads.congr (rd_fmT H.tab (letOf lets (cl Φ a)) (ltr a).g hs hsb (H.code a) hjn
      (H.word.good_real H.tab.unit _)) (Grading.Fm_smul _ _ _)
    -- the presentation of the wrap of the right-nested word
    have hw2 : B.2.1 = (leaves ((flatW ltr u Z).P q.1)).map (optCode lc) := by
      rw [ihj.2.1, H.word.ol_real H.tab.unit, wcode_leaves]
    obtain ⟨C', hCm, c₂, hc₂, hCr⟩ := H.rd_wpj a (leaves ((flatW ltr u Z).P q.1)) (leaves_ne _) q.2
    rw [← hw2] at hCm
    refine ⟨_, List.mem_flatMap.2 ⟨B, hBm, List.mem_map.2 ⟨C', hCm, rfl⟩⟩, c₁ * c₂, S.mul_mem hc₁ hc₂, ?_⟩
    have hk := Reads.congr (Reads.tcomp hF hCr) (smul_comp_smul _ _ _ _)
    have hk2 := Reads.congr (Reads.tcomp hE hk) (Linear.comp_smul _ _ _ _ _ _)
    exact Reads.congr hk2 (by rw [Complex.ofReal_mul]; rfl)

/-- **The regrouping form reads the regrouping of a concatenation** (`splitS`). -/
theorem rd_splitE : ∀ x y : List (GLetter Φ.n),
    Rd (splitE V lets (x.map (cl Φ)) (y.map (cl Φ))) (Spaces.Graded.splitE ltr x y)
  | [], y => by
    obtain ⟨h1, -, g1, -⟩ := H.rd_strand y
    exact Reads.tlam_i' H.tab g1 h1
  | a :: x, y => by
    have ih := rd_splitE x y
    obtain ⟨h1, -, g1, -⟩ := H.rd_strand x
    obtain ⟨h1y, -, g1y, -⟩ := H.rd_strand y
    have hs := H.s a
    have gs := H.good_s a
    have k1 := Reads.twl' H.tab gs hs ih (g1.tensor g1y)
    have k2 := Reads.triv' H.tab (gs.tensor (g1.tensor g1y))
      (l := [lS (letOf lets (cl Φ a))] ++ (splitE V lets (x.map (cl Φ)) (y.map (cl Φ))).2.1)
      (by rw [ih.2.1, r.ol_tensor, hs]) (triv_assocInv _ _ _)
    exact Reads.tcomp k1 k2

/-- **The slide form reads the slide** (the slide isometry). -/
theorem rd_slideT (u : List (GLetter Φ.n)) {X : C} (gX : GoodOb r N X) {lX : List ℕ} (hX : r.ol X = lX) :
    Rd (slideT V (strandOf V lets (u.map (cl Φ))) lX) ((Spaces.Graded.strS ltr u).slide X) := by
  obtain ⟨h1, h2, g1, g2, -, hev⟩ := H.rd_strand u
  have hVX : r.ol ((Spaces.Graded.strS ltr u).V ⊗ X) = (strandOf V lets (u.map (cl Φ))).1 ++ lX := by
    rw [r.ol_tensor, h1, hX]
  have k1 := Reads.trho_i' H.tab (g1.tensor gX) hVX
  have k2 := Reads.twl' H.tab (g1.tensor gX) hVX (Reads.tadj hev) (g2.tensor g1)
  have k3 := Reads.triv' H.tab ((g1.tensor gX).tensor (g2.tensor g1))
    (l := (strandOf V lets (u.map (cl Φ))).1 ++ lX ++ (strandOf V lets (u.map (cl Φ))).2.1 ++
      (strandOf V lets (u.map (cl Φ))).1)
    (by simp only [r.ol_tensor, h1, hX, h2, List.append_assoc])
    (FlatCat.triv_comp (FlatCat.triv_assoc _ _ _) (FlatCat.triv_comp (triv_whiskerLeft _ (triv_assocInv _ _ _))
      (triv_assocInv _ _ _)))
  refine Reads.congr (Reads.tcomp (Reads.tcomp k1 k2) k3) ?_
  unfold GStrand.slide
  simp only [Category.assoc]

/-- **The bending form reads the bent map** (the admissibility test). -/
theorem rd_bendT (x : List (GLetter Φ.n)) {X Y : C} (gX : GoodOb r N X) (gY : GoodOb r N Y) {lX : List ℕ}
    (hX : r.ol X = lX) {t : TM}
    {f : X ⊗ (Spaces.Graded.strS ltr x).V ⟶ Y ⊗ (Spaces.Graded.strS ltr x).V} (hf : Rd t f) :
    Rd (bendT V (strandOf V lets (x.map (cl Φ))) lX t) ((Spaces.Graded.strS ltr x).bend f) := by
  obtain ⟨h1, h2, g1, g2, hc, -⟩ := H.rd_strand x
  have k1 := Reads.trho_i' H.tab gX hX
  have k2 := Reads.twl' H.tab gX hX hc (g1.tensor g2)
  have k3 := Reads.triv' H.tab (gX.tensor (g1.tensor g2))
    (l := lX ++ (strandOf V lets (x.map (cl Φ))).1 ++ (strandOf V lets (x.map (cl Φ))).2.1)
    (by simp only [r.ol_tensor, hX, h1, h2, List.append_assoc]) (triv_assocInv _ _ _)
  have k4 := Reads.twr' H.tab hf (gY.tensor g1) g2 h2
  have k := Reads.comp_triv (Reads.tcomp (Reads.tcomp (Reads.tcomp k1 k2) k3) k4) (FlatCat.triv_assoc _ _ _)
  refine Reads.congr k ?_
  unfold GStrand.bend
  simp only [Category.assoc]

/-- **The presentation of `V V̄`** is read by `pvT`. -/
theorem rd_pvT (x : List (GLetter Φ.n)) :
    ∀ q, RdIn S r mat rows cols (pvT V lets Wl (x.map (cl Φ))) ((flatPv ltr x).j q) := fun q => by
  obtain ⟨h1, h2, g1, g2, -, -⟩ := H.rd_strand x
  have hu := GoodOb.unit (N := N) H.tab.unit
  have h0 : ∀ u, RdIn S r mat rows cols [V.tid [0]] ((ofWord (genWordCat d G) .empty).j u) := fun _ =>
    RdIn.of_reads (List.mem_singleton_self _) (Reads.tid' H.tab hu (ol_unit_zero H.tab))
  obtain ⟨t, ht, c, hc, hw⟩ := H.rd_wrS (ofWord _ .empty) hu h0 x q
  refine ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, c, hc, ?_⟩
  exact Reads.congr (Reads.tcomp (Reads.twl' H.tab g1 h1 (Reads.tlam_i' H.tab g2 h2) (hu.tensor g2)) hw)
    (Linear.comp_smul _ _ _ _ _ _)

/-- **The unbending form reads the unbending along the strand of a string** (`GStrand.unbend`). -/
theorem rd_ubT (u : List (GLetter Φ.n)) {X B : C} (gB : GoodOb r N B) {lB : List ℕ} (hB : r.ol B = lB) {t : TM}
    {h : X ⟶ B ⊗ ((Spaces.Graded.strS ltr u).V ⊗ (Spaces.Graded.strS ltr u).Vb)} (ht : Rd t h) :
    Rd (ubT V t lB (strandOf V lets (u.map (cl Φ))).1 (strandOf V lets (u.map (cl Φ))).2.1
      (strandOf V lets (u.map (cl Φ))).2.2.2) ((Spaces.Graded.strS ltr u).unbend h) := by
  obtain ⟨h1, h2, g1, g2, -, hev⟩ := H.rd_strand u
  have k1 := Reads.twr' H.tab ht (gB.tensor (g1.tensor g2)) g1 h1
  have k2 := Reads.tassoc' H.tab gB (g1.tensor g2) g1 hB (by rw [r.ol_tensor, h1, h2]) h1
  have k3 := Reads.twl' H.tab gB hB (Reads.tcomp (Reads.tassoc' H.tab g1 g2 g1 h1 h2 h1)
    (Reads.tcomp (Reads.twl' H.tab g1 h1 hev (GoodOb.unit H.tab.unit)) (Reads.trho' H.tab g1 h1))) g1
  exact Reads.tcomp k1 (Reads.tcomp k2 k3)

/-- **The slide form of a wrap reads the slide** `GStrand.wrapO A 𝟙`. -/
theorem rd_wrapOT (u : List (GLetter Φ.n)) {X Y : C} (gX : GoodOb r N X) (gY : GoodOb r N Y) {lX lY : List ℕ}
    (hX : r.ol X = lX) (hY : r.ol Y = lY) :
    Rd (wrapOT V lets (u.map (cl Φ)) lX lY) ((Spaces.Graded.strS ltr u).wrapO X (𝟙 (X ⊗ Y))) := by
  obtain ⟨h1, h2, g1, g2, -, -⟩ := H.rd_strand u
  have hXY : r.ol (X ⊗ Y) = lX ++ lY := by rw [r.ol_tensor, hX, hY]
  have k1 := Reads.twl' H.tab g1 h1 (Reads.tid' H.tab (gX.tensor gY) hXY) (gX.tensor gY)
  have k2 := Reads.tassoc_i' H.tab g1 gX gY h1 hX hY
  have hS := H.rd_slideT u gX hX
  have k3 := Reads.twr' H.tab hS ((g1.tensor (gX.tensor g2)).tensor g1) gY hY
  have k4 := Reads.tassoc' H.tab (g1.tensor (gX.tensor g2)) g1 gY
    (by rw [r.ol_tensor, r.ol_tensor, h1, hX, h2]) h1 hY
  refine Reads.congr (Reads.tcomp k1 (Reads.tcomp k2 (Reads.tcomp k3 k4))) ?_
  unfold GStrand.wrapO
  rfl

/-- **The form of the normal shape of a product reads it** (`sigmaN`). -/
theorem rd_sigmaNT (P P' : PObj (genWordCat d G)) (x x' : List (GLetter Φ.n)) (gP : GoodOb r N P.X)
    (gP' : GoodOb r N P'.X) {lProgram lP' : List ℕ} (hP : r.ol P.X = lProgram) (hP' : r.ol P'.X = lP') :
    Rd (sigmaNT V lets lProgram lP' (x.map (cl Φ)) (x'.map (cl Φ))) (sigmaN ltr P P' x x') := by
  obtain ⟨h1, h2, g1, g2, -, -⟩ := H.rd_strand x
  obtain ⟨h1', -, g1', -, -, -⟩ := H.rd_strand x'
  obtain ⟨h1'', -, g1'', -, -, -⟩ := H.rd_strand (x ++ x')
  have k1 := Reads.tassoc' H.tab gP g1 (gP'.tensor g1') hP h1 (by rw [r.ol_tensor, hP', h1'])
  have k2 := Reads.twl' H.tab gP hP (H.rd_wrapOT x gP' g1' hP' h1')
    ((g1.tensor (gP'.tensor g2)).tensor (g1.tensor g1'))
  have k3 := Reads.tassoc_i' H.tab gP (g1.tensor (gP'.tensor g2)) (g1.tensor g1') hP
    (by rw [r.ol_tensor, r.ol_tensor, h1, hP', h2]) (by rw [r.ol_tensor, h1, h1'])
  have hsp := Reads.tadj (H.rd_splitE x x')
  rw [(splitS ltr x x').e_adj] at hsp
  have k4 := Reads.twl' H.tab (gP.tensor (g1.tensor (gP'.tensor g2)))
    (by rw [r.ol_tensor, r.ol_tensor, r.ol_tensor, hP, h1, hP', h2]) hsp g1''
  exact Reads.tcomp k1 (Reads.tcomp k2 (Reads.tcomp k3 k4))

end LetRd

/-! ### The rules -/

/-- **Given rules read by the rule entries of a grading part** (Section 44): the factor list of the entries, and
for every legal rule the object `B_r` with the letter list of its entry, read by letters of the table, every summand
of its presentation read, up to a scalar of `S`, by the listed forms of the entry, and `R` read by the isometry form
of the entry. -/
structure RuleRd (S : Submonoid ℝ) (r : FlatCat d) (mat : ℕ → FM) (rows cols : ℕ → ℕ) (V : LTab) (N : ℕ)
    (lets : List GLetC) (fac : List ℕ) (rules : List RulC) {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G}
    (Rs : GRules ltr) : Prop where
  fac_eq : FactorsC.fac Φ = fac
  B_ol : ∀ x h, r.ol (Rs.B x h).X = (ruleOf rules (cr Φ x)).2.1.1
  B_good : ∀ x h, GoodOb r N (Rs.B x h).X
  B_rd : ∀ x h u, RdIn S r mat rows cols (presJ (ruleOf rules (cr Φ x)).2.1) ((Rs.B x h).j u)
  R_rd : ∀ x h, Reads r mat rows cols (ruleR V lets fac (ruleOf rules (cr Φ x))) (Rs.R x h)

/-- **The flat presentation of the object of a reduction**: the tensor product of the right-nested wraps of the
objects of its steps. -/
def flatPath {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G} (Rs : GRules ltr) :
    {w : List (GLetter Φ.n)} → (P : SPath Φ w) → Pres (genWordCat d G) (P.obj Rs).X
  | _, .done _ => (ofWord _ .empty).pres
  | _, .step sd rest => presTens (flatW ltr sd.p (Rs.B sd.r sd.h)) (flatPath Rs rest)

/-- The flat presentation of the object of a reduction is equivalent to its presentation. -/
theorem flatPath_sim {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G} (Rs : GRules ltr) :
    ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w), PSim (P.obj Rs).pres (flatPath Rs P)
  | _, .done _ => PSim.refl _
  | _, .step sd rest => PSim.tens (flatW_sim ltr sd.p (Rs.B sd.r sd.h)) (flatPath_sim Rs rest)

/-- The first `|p|` codes of the codes of `p` followed by `X` are the codes of `p`. -/
theorem take_codes_append (Φ : Factors) (p : List (GLetter Φ.n)) (X : List LetC) :
    (p.map (cl Φ) ++ X).take p.length = p.map (cl Φ) := by
  rw [← List.length_map (f := cl Φ), List.take_left]

/-- Dropping `|p| + |U|` codes from the codes of `p` followed by `U ++ Q` leaves `Q`. -/
theorem drop_codes_append (Φ : Factors) (p : List (GLetter Φ.n)) (U Q : List LetC) :
    (p.map (cl Φ) ++ (U ++ Q)).drop (p.length + U.length) = Q := by
  have e : p.length = (p.map (cl Φ)).length := by simp
  rw [e, ← List.drop_drop, List.drop_left, List.drop_left]

/-- The codes of the string before a step's position are the coded prefix of the step. -/
theorem take_codes_step {Φ : Factors} {w : List (GLetter Φ.n)} (sd : StepD Φ w) :
    (w.map (cl Φ)).take sd.p.length = sd.p.map (cl Φ) := by
  obtain ⟨p, q, r, h, rfl⟩ := sd
  show ((p ++ (r.lhs Φ ++ q)).map (cl Φ)).take p.length = p.map (cl Φ)
  rw [List.map_append, show p.length = (p.map (cl Φ)).length by simp, List.take_left]

namespace RuleRd

variable {S : Submonoid ℝ} {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ}
  {lc : Λ ⊕ κ → ℕ} {lets : List GLetC} {Wl : List WrapC} {fac : List ℕ} {rules : List RulC} {Φ : Factors}
  {ltr : GLetter Φ.n → GLetS (d := d) G} {Rs : GRules ltr}
  (H : LetRd S r mat rows cols V N lc lets Wl ltr) (HR : RuleRd S r mat rows cols V N lets fac rules Rs)

local notation "Rd" => Reads r mat rows cols

omit H in
include HR in
/-- The left-hand side of the coded rule is the coded left-hand side of the rule. -/
theorem lhs_codes (x : Rule Φ.n) : rLhs fac (cr Φ x) = (x.lhs Φ).map (cl Φ) := by
  rw [← HR.fac_eq]; exact rLhs_cr Φ x

omit H in
include HR in
/-- Readings up to a smaller submonoid of scalars are readings up to a larger one. -/
theorem mono {S' : Submonoid ℝ} (hS : S ≤ S') : RuleRd S' r mat rows cols V N lets fac rules Rs :=
  ⟨HR.fac_eq, HR.B_ol, HR.B_good, fun x h u => (HR.B_rd x h u).mono hS, HR.R_rd⟩

include H HR

/-- **The map with `B_r` bent to the input** at an object read as one code (the unit or a letter of `T`). -/
theorem rd_nT (x : Rule Φ.n) (h : x.Legal Φ) {X : C} (gX : GoodOb r N X) {a : ℕ} (hX : r.ol X = [a]) :
    Rd (nT V (strandOf V lets (rLhs fac (cr Φ x))) (strandOf V lets (rRhs (cr Φ x)))
      (ruleOf rules (cr Φ x)).2.1.1 (ruleR V lets fac (ruleOf rules (cr Φ x))) [a]) ((Rs.rd x h).N X) := by
  obtain ⟨-, h2, g1, g2, -, hev⟩ := H.rd_strand (x.lhs Φ)
  obtain ⟨h1', h2', g1', g2', hc', -⟩ := H.rd_strand x.rhs
  rw [← HR.lhs_codes x] at h2 hev
  rw [← rRhs_cr Φ x] at h1' h2' hc'
  exact GradRd.rd_nT H.tab (Rs.rd x h) _ _ _ _ h2 hev h1' h2' hc' g1 g2 g1' g2' (HR.B_ol x h) (HR.B_good x h)
    (HR.R_rd x h) gX hX

/-- The wrap forms of the object of a step read the summands of the right-nested wrap of `B_r` along the prefix. -/
theorem rd_stepObj (p : List (GLetter Φ.n)) (x : Rule Φ.n) (h : x.Legal Φ) :
    ∀ q, RdIn S r mat rows cols (wrS V lets Wl (p.map (cl Φ)) (presJ (ruleOf rules (cr Φ x)).2.1))
      ((flatW ltr p (Rs.B x h)).j q) :=
  H.rd_wrS (Rs.B x h) (HR.B_good x h) (HR.B_rd x h) p

/-- The letter list of the object of a step. -/
theorem ol_stepObj (p : List (GLetter Φ.n)) (x : Rule Φ.n) (h : x.Legal Φ) :
    r.ol ((Spaces.Graded.strS ltr p).V ⊗ ((Rs.B x h).X ⊗ (Spaces.Graded.strS ltr p).Vb)) =
      wrSrc lets (p.map (cl Φ)) (ruleOf rules (cr Φ x)).2.1.1 := by
  obtain ⟨hP1, hP2, -, -, -, -⟩ := H.rd_strand p
  rw [r.ol_tensor, r.ol_tensor, hP1, HR.B_ol x h, hP2, ← strandOf_wrSrc V]
  simp [List.append_assoc]

/-- **The form of the map of a step reads it** (Section 44: `R` at the bare occurrence, `B_r` slid to the left of
the prefix). -/
theorem rd_stepMapT {w : List (GLetter Φ.n)} (sd : StepD Φ w) :
    Rd (stepMapT V lets rules fac (w.map (cl Φ)) sd.p.length (cr Φ sd.r)) (sd.map Rs) := by
  obtain ⟨p, q, x, h, rfl⟩ := sd
  set u := rLhs fac (cr Φ x) with hu
  have hl := HR.lhs_codes x
  have hr := rRhs_cr Φ x
  have hw : (p ++ (x.lhs Φ ++ q)).map (cl Φ) = p.map (cl Φ) ++ (u ++ q.map (cl Φ)) := by
    rw [hu, hl]; simp
  have hlen : (rLhs fac (cr Φ x)).length = u.length := rfl
  have key : stepMapT V lets rules fac ((p ++ (x.lhs Φ ++ q)).map (cl Φ)) p.length (cr Φ x) =
      tcomp (tcomp (tcomp (splitE V lets (p.map (cl Φ)) (u ++ q.map (cl Φ)))
          (V.twl (strandOf V lets (p.map (cl Φ))).1 (splitE V lets u (q.map (cl Φ)))))
        (tcomp (tcomp (V.twl (strandOf V lets (p.map (cl Φ))).1
            (V.twr (ruleR V lets fac (ruleOf rules (cr Φ x))) (strandOf V lets (q.map (cl Φ))).1))
          (V.tid ((strandOf V lets (p.map (cl Φ))).1 ++ (ruleOf rules (cr Φ x)).2.1.1 ++
            (strandOf V lets (rRhs (cr Φ x))).1 ++ (strandOf V lets (q.map (cl Φ))).1)))
          (V.twr (slideT V (strandOf V lets (p.map (cl Φ))) (ruleOf rules (cr Φ x)).2.1.1)
            ((strandOf V lets (rRhs (cr Φ x))).1 ++ (strandOf V lets (q.map (cl Φ))).1))))
        (V.twl (wrSrc lets (p.map (cl Φ)) (ruleOf rules (cr Φ x)).2.1.1)
          (tadj (tcomp (splitE V lets (p.map (cl Φ)) (rRhs (cr Φ x) ++ q.map (cl Φ)))
            (V.twl (strandOf V lets (p.map (cl Φ))).1 (splitE V lets (rRhs (cr Φ x)) (q.map (cl Φ))))))) := by
    unfold stepMapT
    simp only []
    rw [hw, take_codes_append Φ p, hlen, drop_codes_append Φ p]
  rw [key]
  -- the pieces
  obtain ⟨hP1, hP2, gP1, gP2, -, -⟩ := H.rd_strand p
  obtain ⟨hQ1, -, gQ1, -, -, -⟩ := H.rd_strand q
  obtain ⟨hU1, -, gU1, -, -, -⟩ := H.rd_strand x.rhs
  rw [← hr] at hU1
  have gB := HR.B_good x h
  have hB := HR.B_ol x h
  have s1 := H.rd_splitE p (x.lhs Φ ++ q)
  rw [List.map_append, ← hl] at s1
  have s2 := H.rd_splitE (x.lhs Φ) q
  rw [← hl] at s2
  have t1 := H.rd_splitE p (x.rhs ++ q)
  rw [List.map_append, ← hr] at t1
  have t2 := H.rd_splitE x.rhs q
  rw [← hr] at t2
  obtain ⟨-, -, gL, -⟩ := H.rd_strand (x.lhs Φ)
  have k1 := Reads.tcomp s1 (Reads.twl' H.tab gP1 hP1 s2 (gL.tensor gQ1))
  have k2 := Reads.tcomp t1 (Reads.twl' H.tab gP1 hP1 t2 (gU1.tensor gQ1))
  have kR := Reads.twl' H.tab gP1 hP1 (Reads.twr' H.tab (HR.R_rd x h) (gB.tensor gU1) gQ1 hQ1)
    ((gB.tensor gU1).tensor gQ1)
  have kt := Reads.triv' H.tab (gP1.tensor ((gB.tensor gU1).tensor gQ1))
    (l := (strandOf V lets (p.map (cl Φ))).1 ++ (ruleOf rules (cr Φ x)).2.1.1 ++
      (strandOf V lets (rRhs (cr Φ x))).1 ++ (strandOf V lets (q.map (cl Φ))).1)
    (by simp only [r.ol_tensor, hP1, hB, hU1, hQ1, List.append_assoc])
    (FlatCat.triv_comp (triv_whiskerLeft _ (FlatCat.triv_assoc _ _ _)) (triv_assocInv _ _ _))
  have ksl := Reads.twr' H.tab (H.rd_slideT p gB hB) ((gP1.tensor (gB.tensor gP2)).tensor gP1)
    (gU1.tensor gQ1) (by rw [r.ol_tensor, hU1, hQ1])
  have kst := Reads.comp_triv (Reads.tcomp (Reads.tcomp kR kt) ksl) (FlatCat.triv_assoc _ _ _)
  have ho := HR.ol_stepObj H p x h
  have gO : GoodOb r N ((Spaces.Graded.strS ltr p).V ⊗ ((Rs.B x h).X ⊗ (Spaces.Graded.strS ltr p).Vb)) :=
    gP1.tensor (gB.tensor gP2)
  have kO := Reads.twl' H.tab gO ho (Reads.tadj k2) (H.rd_strand (p ++ (x.rhs ++ q))).2.2.1
  refine Reads.congr (Reads.tcomp (Reads.tcomp k1 kst) kO) ?_
  have e2 := (StepD.ι₂ (ltr := ltr) (⟨p, q, x, h, rfl⟩ : StepD Φ (p ++ (x.lhs Φ ++ q)))).e_adj
  unfold StepD.map
  rw [StepD.ι₂_inv] at e2 ⊢
  rw [← e2]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, StepD.ι₁_hom, RuleD.stepS]
  repeat erw [Category.assoc]
  rfl

/-- The object of a reduction is read by letters of the table. -/
theorem good_obj : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w), GoodOb r N (P.obj Rs).X
  | _, .done _ => GoodOb.unit H.tab.unit
  | _, .step sd rest => by
    obtain ⟨-, -, gP1, gP2, -, -⟩ := H.rd_strand sd.p
    exact (gP1.tensor ((HR.B_good sd.r sd.h).tensor gP2)).tensor (good_obj rest)

/-- **The reduction form reads the map of a reduction** (Lemma 44.1), every summand of its object, up to a scalar
of `S`, by a listed form of the flat presentation, and gives the letter list of its object. -/
theorem rd_pathT : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w),
    Rd (pathT V lets Wl rules fac (codesOf P) (w.map (cl Φ))).1 (P.map Rs) ∧
    (∀ q, RdIn S r mat rows cols (pathT V lets Wl rules fac (codesOf P) (w.map (cl Φ))).2.1
      ((flatPath Rs P).j q)) ∧
    (pathT V lets Wl rules fac (codesOf P) (w.map (cl Φ))).2.2 = r.ol (P.obj Rs).X
  | _, .done w => by
    obtain ⟨h1, -, g1, -⟩ := H.rd_strand w
    have hu := GoodOb.unit (N := N) H.tab.unit
    exact ⟨Reads.tlam_i' H.tab g1 h1, fun _ => RdIn.of_reads (List.mem_singleton_self _)
      (Reads.tid' H.tab hu (ol_unit_zero H.tab)), (ol_unit_zero H.tab).symm⟩
  | w, .step sd rest => by
    obtain ⟨i1, i2, i3⟩ := rd_pathT rest
    have e1 : codesOf (SPath.step sd rest) = (sd.p.length, cr Φ sd.r) :: codesOf rest := rfl
    rw [e1, pathT_cons, StepD.applyAt_eq fac HR.fac_eq sd]
    unfold pathStep
    simp only []
    rw [take_codes_step sd]
    have ho := HR.ol_stepObj H sd.p sd.r sd.h
    have gB := HR.B_good sd.r sd.h
    obtain ⟨-, -, gP1, gP2, -, -⟩ := H.rd_strand sd.p
    obtain ⟨-, -, gV, -, -, -⟩ := H.rd_strand rest.last
    have gO : GoodOb r N (sd.obj Rs).X := gP1.tensor (gB.tensor gP2)
    have gR := (HR.good_obj H rest).tensor gV
    have hm := HR.rd_stepMapT H sd
    have k1 := Reads.twl' H.tab gO ho i1 gR
    have k2 := Reads.triv' H.tab (gO.tensor gR)
      (l := wrSrc lets (sd.p.map (cl Φ)) (ruleOf rules (cr Φ sd.r)).2.1.1 ++
        (pathT V lets Wl rules fac (codesOf rest) (sd.out.map (cl Φ))).1.2.1)
      (by rw [← ho, i1.2.1, r.ol_tensor]) (triv_assocInv _ _ _)
    refine ⟨?_, fun q => ?_, ?_⟩
    · refine Reads.congr (Reads.tcomp (Reads.tcomp hm k1) k2) ?_
      show _ = sd.map Rs ≫ (sd.obj Rs).X ◁ rest.map Rs ≫ (α_ _ _ _).inv
      repeat erw [Category.assoc]
    · obtain ⟨t1, h1, c₁, hc₁, r1⟩ := HR.rd_stepObj H sd.p sd.r sd.h q.1
      obtain ⟨t2, h2, c₂, hc₂, r2⟩ := i2 q.2
      refine ⟨_, mem_pairsT h1 h2, c₁ * c₂, S.mul_mem hc₁ hc₂, ?_⟩
      have hk := Reads.congr (Reads.ttens H.tab r1 r2 (H.word.good_real H.tab.unit _)
        (H.word.good_real H.tab.unit _)) (smul_tensorHom_smul _ _ _ _)
      exact Reads.congr hk (by rw [Complex.ofReal_mul]; rfl)
    · show wrSrc lets (sd.p.map (cl Φ)) (ruleOf rules (cr Φ sd.r)).2.1.1 ++
        (pathT V lets Wl rules fac (codesOf rest) (sd.out.map (cl Φ))).2.2 = _
      rw [i3, ← ho]
      exact (r.ol_tensor _ _).symm

omit H HR in
/-- The map of a reduction into a given final string has the reading of the map of the reduction. -/
theorem rd_mapTo {w x : List (GLetter Φ.n)} (P : SPath Φ w) (h : P.last = x) {t : TM}
    (ht : Rd t (P.map Rs)) : Rd t (P.mapTo Rs h) :=
  Reads.comp_triv ht (triv_whiskerLeft _ (FlatCat.triv_eqToHom _))

/-- **The conjugate of a map by two complete reductions** (Section 44, `conjLM`) is read by `conjT` at the forms of
the two reductions. -/
theorem rd_conjT {A B : PObj (genWordCat d G)} {x y w' : List (GLetter Φ.n)} (L : SPath Φ y) (M : SPath Φ x)
    (hL : L.last = w') (hM : M.last = w') (gA : GoodOb r N A.X) (gB : GoodOb r N B.X) {lA lB : List ℕ}
    (hA : r.ol A.X = lA) (hB : r.ol B.X = lB) {tF : TM}
    {F : A.X ⊗ (Spaces.Graded.strS ltr x).V ⟶ B.X ⊗ (Spaces.Graded.strS ltr y).V} (hF : Rd tF F) :
    Rd (conjT V lA lB (pathT V lets Wl rules fac (codesOf M) (x.map (cl Φ)))
      (pathT V lets Wl rules fac (codesOf L) (y.map (cl Φ))) (strandOf V lets (w'.map (cl Φ))).1 tF)
      (conjLM Rs L M hL hM F) := by
  obtain ⟨M1, -, M3⟩ := HR.rd_pathT H M
  obtain ⟨L1, -, L3⟩ := HR.rd_pathT H L
  obtain ⟨hv1, -, gv, -, -, -⟩ := H.rd_strand w'
  obtain ⟨-, -, gx, -, -, -⟩ := H.rd_strand x
  have gM := HR.good_obj H M
  have gL := HR.good_obj H L
  have c1 := Reads.tassoc' H.tab gA gM gv hA M3.symm hv1
  have c2 := Reads.twl' H.tab gA hA (Reads.tadj (rd_mapTo M hM M1)) gx
  have c4 := Reads.twl' H.tab gB hB (rd_mapTo L hL L1) (gL.tensor gv)
  have c5 := Reads.tassoc_i' H.tab gB gL gv hB L3.symm hv1
  exact Reads.tcomp c1 (Reads.tcomp c2 (Reads.tcomp hF (Reads.tcomp c4 c5)))

end RuleRd


/-! ### The input letters -/

/-- **Given input letters read by the answer entries of a grading part** (Section 44), the input letter `z` at the
entry number `ze z`: its object with the letter list of the entry, `A_Z` with the letter list of the entry read by
letters of the table and every summand of its presentation read, up to a scalar of `S`, by the listed forms, the
string of its label as the string of the label exponents, and `e_Z` read by the embedding form of the entry. -/
structure InRd (S : Submonoid ℝ) (r : FlatCat d) (mat : ℕ → FM) (rows cols : ℕ → ℕ) (V : LTab) (N : ℕ)
    (lets : List GLetC) (fac : List ℕ) (ans : List AnsC) {gc : GradedChecks (d := d) G} (gi : GradedInputs G gc)
    (ze : gi.ι → ℕ) : Prop where
  fac_eq : FactorsC.fac gc.Φ = fac
  Z_ol : ∀ z, r.ol (gi.Z z) = (entOf ans (ze z)).1
  Z_good : ∀ z, GoodOb r N (gi.Z z)
  A_ol : ∀ z, r.ol (gi.A z).X = (entOf ans (ze z)).2.2.1.1
  A_good : ∀ z, GoodOb r N (gi.A z).X
  A_rd : ∀ z u, RdIn S r mat rows cols (presJ (entOf ans (ze z)).2.2.1) ((gi.A z).j u)
  v_codes : ∀ z, (gi.v z).map (cl gc.Φ) = ansStr fac (entOf ans (ze z)).2.1
  e_rd : ∀ z, Reads r mat rows cols (ansE V lets fac (entOf ans (ze z))) (gi.e z)

/-- **The flat presentation of the presented object of a word of input letters**: `A_Z`, then the right-nested
wrap of the flat presentation of the rest. -/
def flatNobj (gc : GradedChecks (d := d) G) (gi : GradedInputs G gc) :
    (es : List gi.ι) → Pres (genWordCat d G) (nobj gc gi (inWord gc gi es)).X
  | [] => (PObj.ofWord _ .empty).pres
  | [e] => (gi.A e).pres
  | e :: e' :: es => ((gi.A e).tensor (flatW gc.ltr (gi.v e) (flatNobj gc gi (e' :: es)).obj).obj).pres

/-- The flat presentation is equivalent to the presentation of the object. -/
theorem flatNobj_sim (gc : GradedChecks (d := d) G) (gi : GradedInputs G gc) :
    ∀ es : List gi.ι, PSim (nobj gc gi (inWord gc gi es)).pres (flatNobj gc gi es)
  | [] => PSim.refl _
  | [_] => PSim.refl _
  | e :: e' :: es => by
    have ih := flatNobj_sim gc gi (e' :: es)
    have hw : PSim ((Spaces.Graded.strS gc.ltr (gi.v e)).wr (nobj gc gi (inWord gc gi (e' :: es))))
        ((Spaces.Graded.strS gc.ltr (gi.v e)).wr (flatNobj gc gi (e' :: es)).obj) := by
      refine ⟨?_, ?_⟩
      · have := (Spaces.Graded.strS gc.ltr (gi.v e)).mem_wrap ih.1
        rw [id_whiskerRight, whiskerLeft_id] at this
        exact this
      · have := (Spaces.Graded.strS gc.ltr (gi.v e)).mem_wrap ih.2
        rw [id_whiskerRight, whiskerLeft_id] at this
        exact this
    exact PSim.tens (PSim.refl (gi.A e).pres) (hw.trans (flatW_sim gc.ltr _ _))

namespace InRd

variable {S : Submonoid ℝ} {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ}
  {lc : Λ ⊕ κ → ℕ} {lets : List GLetC} {Wl : List WrapC} {fac : List ℕ} {ans : List AnsC}
  {gc : GradedChecks (d := d) G} {gi : GradedInputs G gc} {ze : gi.ι → ℕ}
  (H : LetRd S r mat rows cols V N lc lets Wl gc.ltr) (HI : InRd S r mat rows cols V N lets fac ans gi ze)

local notation "Rd" => Reads r mat rows cols

include HI in
/-- Readings up to a smaller submonoid of scalars are readings up to a larger one. -/
theorem mono {S' : Submonoid ℝ} (hS : S ≤ S') : InRd S' r mat rows cols V N lets fac ans gi ze :=
  ⟨HI.fac_eq, HI.Z_ol, HI.Z_good, HI.A_ol, HI.A_good, fun z u => (HI.A_rd z u).mono hS, HI.v_codes, HI.e_rd⟩

include HI in
/-- **The string of a word of input letters** read as codes. -/
theorem nstr_inWord : ∀ es : List gi.ι,
    (nstr gc gi (inWord gc gi es)).map (cl gc.Φ) = nsL fac ans (es.map ze)
  | [] => rfl
  | [e] => by
    show (gi.v e).map (cl gc.Φ) = nsL fac ans [ze e]
    rw [HI.v_codes e]
    simp [nsL, entStr]
  | e :: e' :: es => by
    have h0 : nstr gc gi (inWord gc gi (e :: e' :: es)) = gi.v e ++ nstr gc gi (inWord gc gi (e' :: es)) := rfl
    rw [h0, List.map_append, nstr_inWord (e' :: es), HI.v_codes e]
    simp [nsL, entStr]

include H HI

/-- **The presented object of a word of input letters**: its letter list, read by letters of the table. -/
theorem ol_nobj : ∀ es : List gi.ι, es ≠ [] →
    r.ol (nobj gc gi (inWord gc gi es)).X = noL V lets fac ans (es.map ze) ∧
      GoodOb r N (nobj gc gi (inWord gc gi es)).X
  | [], h => absurd rfl h
  | [e], _ => ⟨HI.A_ol e, HI.A_good e⟩
  | e :: e' :: es, _ => by
    obtain ⟨ih1, ih2⟩ := ol_nobj (e' :: es) (List.cons_ne_nil _ _)
    obtain ⟨h1, h2, g1, g2, -, -⟩ := H.rd_strand (gi.v e)
    rw [HI.v_codes e] at h1 h2
    refine ⟨?_, (HI.A_good e).tensor (g1.tensor (ih2.tensor g2))⟩
    show r.ol ((gi.A e).X ⊗ ((Spaces.Graded.strS gc.ltr (gi.v e)).V ⊗
      ((nobj gc gi (inWord gc gi (e' :: es))).X ⊗ (Spaces.Graded.strS gc.ltr (gi.v e)).Vb))) = _
    rw [r.ol_tensor, r.ol_tensor, r.ol_tensor, HI.A_ol e, h1, h2, ih1]
    simp [noL, entStr]

/-- **The normal-shape form reads the normal shape of a word of input letters** (Section 44, `nmap`). -/
theorem rd_nmapT : ∀ es : List gi.ι, es ≠ [] →
    Rd (nmapT V lets fac ans (es.map ze)) (nmap gc gi (inWord gc gi es))
  | [], h => absurd rfl h
  | [e], _ => HI.e_rd e
  | e :: e' :: es, _ => by
    have k1 := HI.e_rd e
    have k2 := rd_nmapT (e' :: es) (List.cons_ne_nil _ _)
    obtain ⟨o2, g2⟩ := HI.ol_nobj H (e' :: es) (List.cons_ne_nil _ _)
    obtain ⟨-, -, gv, -, -, -⟩ := H.rd_strand (gi.v e)
    obtain ⟨-, -, gv', -, -, -⟩ := H.rd_strand (nstr gc gi (inWord gc gi (e' :: es)))
    have kt := Reads.ttens H.tab k1 k2 ((HI.A_good e).tensor gv) (g2.tensor gv')
    have ks := H.rd_sigmaNT (gi.A e) (nobj gc gi (inWord gc gi (e' :: es))) (gi.v e)
      (nstr gc gi (inWord gc gi (e' :: es))) (HI.A_good e) g2 (HI.A_ol e) o2
    rw [HI.v_codes e, HI.nstr_inWord (e' :: es)] at ks
    exact Reads.tcomp kt ks

/-- **The presenting-map forms read the summands of the flat presentation** of a word of input letters, up to a
scalar of `S`. -/
theorem rd_noJ : ∀ (es : List gi.ι) (q : (flatNobj gc gi es).ι),
    RdIn S r mat rows cols (noJ V lets Wl fac ans (es.map ze)) ((flatNobj gc gi es).j q)
  | [], _ => RdIn.of_reads (List.mem_singleton_self _)
      (Reads.tid' H.tab (GoodOb.unit H.tab.unit) (ol_unit_zero H.tab))
  | [e], q => HI.A_rd e q
  | e :: e' :: es, q => by
    obtain ⟨t1, h1, c₁, hc₁, r1⟩ := HI.A_rd e q.1
    obtain ⟨-, g2⟩ := HI.ol_nobj H (e' :: es) (List.cons_ne_nil _ _)
    have ih := rd_noJ (e' :: es)
    obtain ⟨t2, h2, c₂, hc₂, r2⟩ := H.rd_wrS (flatNobj gc gi (e' :: es)).obj g2 ih (gi.v e) q.2
    rw [HI.v_codes e] at h2
    have hmem : V.ttens t1 t2 ∈ noJ V lets Wl fac ans ((e :: e' :: es).map ze) := by
      show V.ttens t1 t2 ∈ pairsT V (presJ (entOf ans (ze e)).2.2.1)
        (wrS V lets Wl (entStr fac ans (ze e)) (noJ V lets Wl fac ans ((e' :: es).map ze)))
      exact mem_pairsT h1 h2
    refine ⟨_, hmem, c₁ * c₂, S.mul_mem hc₁ hc₂, ?_⟩
    have hk := Reads.congr (Reads.ttens H.tab r1 r2 (H.word.good_real H.tab.unit _)
      (H.word.good_real H.tab.unit _)) (smul_tensorHom_smul _ _ _ _)
    exact Reads.congr hk (by rw [Complex.ofReal_mul]; rfl)

end InRd

/-! ### The bridges and the cuts -/

/-- **Given bridges read by the bridge entries of a grading part** (Section 44), the index `i` at the entry number
`idx i`, in a flat reading with the facts of the model on the letter table: every letter of the problem is read by
its code, `D_i` and `D'_i` by the codes of the entry, and `a_i` by the slot form of the entry. -/
structure BrgRd (r : FlatCat d) (mat : ℕ → FM) (rows cols : ℕ → ℕ) (V : LTab) (N : ℕ) (brg : List BrgC)
    {κo Λo : Type} {Ro : κo → C} {Do : Λo → C} (br : Bridges d Ro Do) (lc : Λo ⊕ κo → ℕ) (idx : br.I → ℕ) :
    Prop where
  tab : ModelTab r mat rows cols V N
  letter : ∀ x, r.ol (gl Ro Do x) = [lc x]
  letter_good : ∀ x, lc x ≤ N
  D : ∀ i, r.ol (br.Db i) = [dC brg (idx i)]
  D' : ∀ i, r.ol (br.Db' i) = [dPC brg (idx i)]
  D_good : ∀ i, dC brg (idx i) ≤ N
  D'_good : ∀ i, dPC brg (idx i) ≤ N
  a : ∀ i, Reads r mat rows cols (brgA (brg.getD (idx i) default)) (br.a i)


namespace BrgRd

variable {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ} {brg : List BrgC}
  {κo Λo : Type} {Ro : κo → C} {Do : Λo → C} {br : Bridges d Ro Do} {lc : Λo ⊕ κo → ℕ} {idx : br.I → ℕ}
  (H : BrgRd r mat rows cols V N brg br lc idx)
include H

local notation "Rd" => Reads r mat rows cols

/-- The projection `e_i = a_i a_i^†` of a bridge is read by the projection form of its entry. -/
theorem rd_brgE (i : br.I) : Rd (brgE (brg.getD (idx i) default)) (br.a i ≫ d.adjoint (br.a i)) :=
  rd_brgE_of (H.a i)

/-- Every original letter realizes as a good object. -/
theorem good_letter (x : Λo ⊕ κo) : GoodOb r N (gl Ro Do x) :=
  GoodOb.of_ol (H.letter x) (by simp) (by simpa using H.letter_good x)

/-- The source object `D_i` of every bridge index is good. -/
theorem good_D (i : br.I) : GoodOb r N (br.Db i) :=
  GoodOb.of_ol (H.D i) (by simp) (by simpa using H.D_good i)

/-- The target object `D'_i` of every bridge index is good. -/
theorem good_D' (i : br.I) : GoodOb r N (br.Db' i) :=
  GoodOb.of_ol (H.D' i) (by simp) (by simpa using H.D'_good i)

/-- The letter list of the realization of a list of original letters is the code list `rlC` of
    their codes. -/
theorem ol_realL : ∀ w : List (Λo ⊕ κo), r.ol (Spaces.Graded.Cut.realL Ro Do w) = rlC (w.map lc)
  | [] => by
    show r.ol (𝟙_ C) = rlC []
    rw [ol_unit_zero H.tab]; rfl
  | x :: w => by
    show r.ol (gl Ro Do x ⊗ Spaces.Graded.Cut.realL Ro Do w) = _
    rw [r.ol_tensor, H.letter x, ol_realL w]
    simp [rlC]

/-- The realization of every list of original letters is good. -/
theorem good_realL : ∀ w : List (Λo ⊕ κo), GoodOb r N (Spaces.Graded.Cut.realL Ro Do w)
  | [] => GoodOb.unit H.tab.unit
  | x :: w => (H.good_letter x).tensor (good_realL w)

/-- The letter list of the cut object `L(w)` between bridge indices `i` and `k` is its code list
    `loC`. -/
theorem ol_Lo (w : List (Λo ⊕ κo)) (i k : br.I) :
    r.ol (Spaces.Graded.Cut.Lo br w i k) = loC brg (w.map lc) (idx i) (idx k) := by
  simp only [Spaces.Graded.Cut.Lo, r.ol_tensor, H.D' i, H.ol_realL w, H.D k, loC]

/-- The cut object `L(w)` between bridge indices is good. -/
theorem good_Lo (w : List (Λo ⊕ κo)) (i k : br.I) : GoodOb r N (Spaces.Graded.Cut.Lo br w i k) :=
  (H.good_D' i).tensor ((H.good_realL w).tensor (H.good_D k))

/-- **The joining form reads the joining of the readings of two lists** (`Cut.appL`). -/
theorem rd_appLT : ∀ w w' : List (Λo ⊕ κo),
    Rd (appLT V (w.map lc) (w'.map lc)) (Spaces.Graded.Cut.appL Ro Do w w')
  | [], w' => Reads.tlam' H.tab (H.good_realL w') (H.ol_realL w')
  | x :: w, w' => by
    have k1 := Reads.tassoc' H.tab (H.good_letter x) (H.good_realL w) (H.good_realL w') (H.letter x)
      (H.ol_realL w) (H.ol_realL w')
    have k2 := Reads.twl' H.tab (H.good_letter x) (H.letter x) (rd_appLT w w') (H.good_realL (w ++ w'))
    exact Reads.tcomp k1 k2

/-- **The insertion form reads the insertion of `a_j` at a join** (`Cut.ins`). -/
theorem rd_insT (w w' : List (Λo ⊕ κo)) (i j k : br.I) :
    Rd (insT V brg (w.map lc) (w'.map lc) (idx i) (idx j) (idx k)) (Spaces.Graded.Cut.ins br w w' i j k) := by
  have hV := H.tab
  have gD'i := H.good_D' i
  have gDk := H.good_D k
  have gDj := H.good_D j
  have gD'j := H.good_D' j
  have gw := H.good_realL w
  have gw' := H.good_realL w'
  have ow := H.ol_realL w
  have ow' := H.ol_realL w'
  have k1 := Reads.twl' hV gD'i (H.D' i)
    (Reads.twr' hV (Reads.tadj (H.rd_appLT w w')) (gw.tensor gw') gDk (H.D k)) ((gw.tensor gw').tensor gDk)
  have k2 := Reads.twl' hV gD'i (H.D' i)
    (Reads.tassoc' hV gw gw' gDk ow ow' (H.D k)) (gw.tensor (gw'.tensor gDk))
  have owk : r.ol (Spaces.Graded.Cut.realL Ro Do w' ⊗ br.Db k) = rlC (w'.map lc) ++ [dC brg (idx k)] := by
    rw [r.ol_tensor, ow', H.D k]
  have k3 := Reads.tassoc_i' hV gD'i gw (gw'.tensor gDk) (H.D' i) ow owk
  have k4a := Reads.tlam_i' hV (gw'.tensor gDk) owk
  have k4b := Reads.twr' hV (H.a j) (gDj.tensor gD'j) (gw'.tensor gDk) owk
  have k4c := Reads.tassoc' hV gDj gD'j (gw'.tensor gDk) (H.D j) (H.D' j) owk
  have k4 := Reads.twl' hV (gD'i.tensor gw) (by rw [r.ol_tensor, H.D' i, ow])
    (Reads.tcomp k4a (Reads.tcomp k4b k4c)) (gDj.tensor (gD'j.tensor (gw'.tensor gDk)))
  have k5 := Reads.tassoc_i' hV (gD'i.tensor gw) gDj (gD'j.tensor (gw'.tensor gDk))
    (by rw [r.ol_tensor, H.D' i, ow]) (H.D j) (by rw [r.ol_tensor, H.D' j, owk])
  have k6 := Reads.twr' hV (Reads.tassoc' hV gD'i gw gDj (H.D' i) ow (H.D j))
    (gD'i.tensor (gw.tensor gDj)) (gD'j.tensor (gw'.tensor gDk))
    (by rw [r.ol_tensor, H.D' j, owk])
  exact Reads.tcomp k1 (Reads.tcomp k2 (Reads.tcomp k3 (Reads.tcomp k4 (Reads.tcomp k5 k6))))

/-- The realized product word of every path is good. -/
theorem good_Pw : ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : Spaces.Graded.Cut.Paths br w i k),
    GoodOb r N (real (Spaces.Graded.Cut.Lc br) (Spaces.Graded.Cut.Pw br w i k p))
  | [], i, k, _ => H.good_Lo [] i k
  | [x], i, k, _ => H.good_Lo [x] i k
  | x :: x' :: w, i, k, ⟨j, q⟩ => (H.good_Lo [x] i j).tensor (good_Pw (x' :: w) j k q)

/-- **The form of the inner insertions reads `J` along a path** (`Cut.J`). -/
theorem rd_JT : ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : Spaces.Graded.Cut.Paths br w i k),
    Rd (JT V brg (w.map lc) (idx i) (idx k) (pathIdx br idx p)) (Spaces.Graded.Cut.J br w i k p)
  | [], i, k, _ => Reads.tid' H.tab (H.good_Lo [] i k) (H.ol_Lo [] i k)
  | [x], i, k, _ => Reads.tid' H.tab (H.good_Lo [x] i k) (H.ol_Lo [x] i k)
  | x :: x' :: w, i, k, ⟨j, q⟩ => by
    have k1 := H.rd_insT [x] (x' :: w) i j k
    have k2 := Reads.twl' H.tab (H.good_Lo [x] i j) (H.ol_Lo [x] i j) (rd_JT (x' :: w) j k q)
      (H.good_Pw (x' :: w) j k q)
    exact Reads.tcomp k1 k2

/-- **The block form reads the block** of a map between the readings of two lists (`Cut.tildeL`). -/
theorem rd_tildeLT {w w' : List (Λo ⊕ κo)} {i k : br.I} (p : Spaces.Graded.Cut.Paths br w i k)
    (q : Spaces.Graded.Cut.Paths br w' i k)
    {F : Spaces.Graded.Cut.realL Ro Do w ⟶ Spaces.Graded.Cut.realL Ro Do w'} {t : TM} (hF : Rd t F) :
    Rd (tildeLT V brg (w.map lc) (w'.map lc) (idx i) (idx k) (pathIdx br idx p) (pathIdx br idx q) t)
      (Spaces.Graded.Cut.tildeL br p q F) := by
  have k2 := Reads.twl' H.tab (H.good_D' i) (H.D' i)
    (Reads.twr' H.tab hF (H.good_realL w') (H.good_D k) (H.D k)) ((H.good_realL w').tensor (H.good_D k))
  exact Reads.tcomp (Reads.tadj (H.rd_JT w i k p)) (Reads.tcomp k2 (H.rd_JT w' i k q))

/-- The map `φ` at a leaf word is read by its listed form `phiLeaf`. -/
theorem rd_phiLeaf (hlc : ∀ x, lc x ≠ 0) (o : Option (Λo ⊕ κo)) :
    Rd (phiLeaf V (optCode lc o)) (Spaces.Graded.Cut.phiW Ro Do (leafO o)) := by
  cases o with
  | none =>
    have e : phiLeaf V (optCode lc none) = LTab.tid V [0] := ite_eq_left rfl
    rw [e]
    exact Reads.tid' H.tab (GoodOb.unit H.tab.unit) (ol_unit_zero H.tab)
  | some x =>
    have e : phiLeaf V (optCode lc (some x)) = tadj (LTab.trho V [lc x]) := ite_eq_right (hlc x)
    rw [e]
    exact Reads.trho_i' H.tab (H.good_letter x) (H.letter x)

/-- **The form of a right-nested word of leaves reads the word through its letters** (`Cut.phiW`). -/
theorem rd_phiWC (hlc : ∀ x, lc x ≠ 0) : ∀ l : List (Option (Λo ⊕ κo)),
    Rd (phiWC V (l.map (optCode lc))) (Spaces.Graded.Cut.phiW Ro Do (rnest l))
  | [] => Reads.tid' H.tab (GoodOb.unit H.tab.unit) (ol_unit_zero H.tab)
  | [o] => H.rd_phiLeaf hlc o
  | o :: o' :: l => by
    have k1 := Reads.ttens H.tab (H.rd_phiLeaf hlc o) (rd_phiWC hlc (o' :: l)) (H.good_realL _) (H.good_realL _)
    have k2 := H.rd_appLT (Spaces.Graded.Cut.flatW (leafO o)) (Spaces.Graded.Cut.flatW (rnest (o' :: l)))
    rw [← fltC_leaf hlc o, ← fltC_codes hlc (o' :: l)] at k2
    exact Reads.tcomp k1 k2

/-- **The form of a map read through the letters of its words** (`Cut.listc`). -/
theorem rd_listcT (hlc : ∀ x, lc x ≠ 0) (lx ly : List (Option (Λo ⊕ κo))) {f : TM}
    {φ : real (gl Ro Do) (rnest lx) ⟶ real (gl Ro Do) (rnest ly)} (hf : Rd f φ) :
    Rd (listcT V (lx.map (optCode lc)) (ly.map (optCode lc)) f) (Spaces.Graded.Cut.listc (d := d) φ) :=
  Reads.tcomp (Reads.tadj (H.rd_phiWC hlc lx)) (Reads.tcomp hf (H.rd_phiWC hlc ly))

/-- **The block form reads the block of a map between right-nested words** (`Cut.tilde`). -/
theorem rd_tildeT (hlc : ∀ x, lc x ≠ 0) (lx ly : List (Option (Λo ⊕ κo))) {i k : br.I}
    (p : Spaces.Graded.Cut.Paths br (Spaces.Graded.Cut.flatW (rnest lx)) i k)
    (q : Spaces.Graded.Cut.Paths br (Spaces.Graded.Cut.flatW (rnest ly)) i k) {f : TM}
    {φ : real (gl Ro Do) (rnest lx) ⟶ real (gl Ro Do) (rnest ly)} (hf : Rd f φ) :
    Rd (tildeT V brg (lx.map (optCode lc)) (ly.map (optCode lc)) (idx i) (idx k)
      (pathIdx br idx p) (pathIdx br idx q) f) (Spaces.Graded.Cut.tilde br p q φ) := by
  have h := H.rd_tildeLT p q (H.rd_listcT hlc lx ly hf)
  rw [← fltC_codes hlc lx, ← fltC_codes hlc ly] at h
  exact h

/-- **The form of the insertion at the two ends reads it** (`Cut.ambG`). -/
theorem rd_ambGT (w : List (Λo ⊕ κo)) (i k : br.I) :
    Rd (ambGT V brg (idx i) (idx k) (rlC (w.map lc)))
      (Spaces.Graded.Cut.ambG (X := Spaces.Graded.Cut.realL Ro Do w) (br.a i) (br.a k)) := by
  have hV := H.tab
  have gX := H.good_realL w
  have oX := H.ol_realL w
  have gDi := H.good_D i
  have gD'i := H.good_D' i
  have gDk := H.good_D k
  have gD'k := H.good_D' k
  have k1 := Reads.tlam_i' hV gX oX
  have k2 := Reads.twr' hV (H.a i) (gDi.tensor gD'i) gX oX
  have k3 := Reads.twl' hV (gDi.tensor gD'i) (by rw [r.ol_tensor, H.D i, H.D' i])
    (Reads.tcomp (Reads.trho_i' hV gX oX) (Reads.twl' hV gX oX (H.a k) (gDk.tensor gD'k)))
    (gX.tensor (gDk.tensor gD'k))
  have k4 := Reads.tassoc' hV gDi gD'i (gX.tensor (gDk.tensor gD'k)) (H.D i) (H.D' i)
    (by rw [r.ol_tensor, oX, r.ol_tensor, H.D k, H.D' k])
  have k5 := Reads.twl' hV gDi (H.D i) (Reads.twl' hV gD'i (H.D' i)
    (Reads.tassoc_i' hV gX gDk gD'k oX (H.D k) (H.D' k)) ((gX.tensor gDk).tensor gD'k))
    (gD'i.tensor ((gX.tensor gDk).tensor gD'k))
  have k6 := Reads.twl' hV gDi (H.D i) (Reads.tassoc_i' hV gD'i (gX.tensor gDk) gD'k (H.D' i)
    (by rw [r.ol_tensor, oX, H.D k]) (H.D' k)) ((gD'i.tensor (gX.tensor gDk)).tensor gD'k)
  exact Reads.tcomp k1 (Reads.tcomp k2 (Reads.tcomp k3 (Reads.tcomp k4 (Reads.tcomp k5 k6))))

end BrgRd

end GradRd

end SymPlGH.Decision.Compile.Bal.Graded
