module

public import SymPlGH.Evaluation.Odd.Fine.PaddedFamRule
public import SymPlGH.Evaluation.Odd.Record.PadRestrict
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPads

/-!
# The padding at a shore restricted to the pads of a matching cut (Lemma 15.16)

Lemma 15.16 (both sides intertwine the passage through `eW`, and tensoring with `eW` is
faithful), Lemma 15.16 (the pads `S = eF_A(V)` and `Sᵛ = F_A(V)ᵛ e` of the matching cut; `M := pW`, `H := Wᵛp`, the
left presentation through `χ`, the right one through its mate).

For a shore `s` of shores on one wire, in the words with the projection letters, and sub-pads `m'`, `h'` of its pads
`M = pW`, `Mᵛ` (isometries `i`, `i'` whose range projections are the left and the right action of a position `z`
commuting with the cut probe `D`):

* `Shores.extPadJoint_commL`, `Shores.extPadJoint_commR`: the Morita factor `χ` and its mate along the evaluation
  commute with the range projections of `i` and `i'`;
* `Shores.extPadJoint`: **the padded presentations of the probe of the shore with the pads `m'`, `h'`**, through the
  restricted Morita factor and mate;
* `Shores.extPadJoint_restrictsL`, `Shores.extPadJoint_restrictsR`: they are the restrictions of the padding at the
  shore (`Shores.extPadding`), with the same coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains ReadWords Detectors
open SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations (RestrictsL RestrictsR)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

variable {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  (act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))))
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))} {τ : Type} (Sh : Shores act' τ)

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P) (s : τ)
  (ι : (Sh.sh s).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
  (range : BimCat.adj ι ≫ ι = unitLeft (Sh.sh s).S.G.p (FO R hV hp P pP))
  (pF : UnitCommutes (Sh.sh s).S.G.p (FO R hV hp P pP)) (hsd : (Sh.sh s).S.A.SnakeDual)

variable {Sh s} {m' h' : ShoreLetter τ ⊕ ProjLetter act₀}
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **The Morita factor of the shore commutes with the range projection of a sub-pad** cut by a position commuting
with the cut probe. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadJoint_commL
    (hD : UnitCommutes z (Sh.sh s).S.X.DF.obj)
    {i : extRead act₀ Sh.read m' ⟶ (Sh.sh s).S.A.M} (hr : BimCat.adj i ≫ i = unitLeft z (Sh.sh s).S.A.M) :
    (Sh.sh s).S.X.chiL ≫ ((BimCat.adj i ≫ i) ▷ (Sh.sh s).S.X.P) =
      ((Sh.sh s).S.X.DF.obj ◁ (BimCat.adj i ≫ i)) ≫ (Sh.sh s).S.X.chiL := by
  rw [hr]
  exact unitLeft_pad_comm _ hD

/-- **The mate of the Morita factor commutes with the range projection of a dual sub-pad.** -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadJoint_commR
    (hD : UnitCommutes z (Sh.sh s).S.X.DF.obj)
    {i' : extRead act₀ Sh.read h' ⟶ (Sh.sh s).S.A.Md} (hr' : BimCat.adj i' ≫ i' = unitRight z (Sh.sh s).S.A.Md) :
    evMate (Sh.sh s).S.X.chiL ≫ ((Sh.sh s).S.X.P ◁ (BimCat.adj i' ≫ i')) =
      ((BimCat.adj i' ≫ i') ▷ (Sh.sh s).S.X.DF.obj) ≫ evMate (Sh.sh s).S.X.chiL := by
  rw [hr']
  exact unitRight_pad_comm _ hD

variable (Sh s)

/-- **The padding at a shore with the sub-pads `m'`, `h'`** (Lemma 15.16): the
descended probe of the shore `s` with the pads `m'`, `h'`, the left presentation through the Morita factor restricted
to `m'`, the right one through its mate along the evaluation restricted to `h'`. -/
def _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadJoint
    (hD : UnitCommutes z (Sh.sh s).S.X.DF.obj)
    (i : extRead act₀ Sh.read m' ⟶ (Sh.sh s).S.A.M) (hi : i ≫ BimCat.adj i = 𝟙 _)
    (hr : BimCat.adj i ≫ i = unitLeft z (Sh.sh s).S.A.M)
    (i' : extRead act₀ Sh.read h' ⟶ (Sh.sh s).S.A.Md) (hi' : i' ≫ BimCat.adj i' = 𝟙 _)
    (hr' : BimCat.adj i' ≫ i' = unitRight z (Sh.sh s).S.A.Md)
    (lc' : ∀ {A B : Words (extRead act₀ Sh.read)} {f g : A ⟶ B}, .letter m' ◁ f = .letter m' ◁ g → f = g)
    (rc' : ∀ {A B : Words (extRead act₀ Sh.read)} {f g : A ⟶ B}, f ▷ .letter h' = g ▷ .letter h' → f = g) :
    PaddingPresentations (BimCat.wordCoordReading (extRead act₀ Sh.read)) (.letter m') (.letter h')
      (.letter (Sum.inl (.P s))) :=
  wordPadding R hV hp P pP ι (read := extRead act₀ Sh.read) (m := m') (h := h') (x := Sum.inl (.P s))
    (restrictChi BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL i)
    (restrictChi_unitary (d := BimCat.bimMonoidalDagger) _ (Sh.sh s).S.X.chiL_unitary hi
      (Shores.extPadJoint_commL (R := R) (hV := hV) (act₀ := act₀) hD hr))
    (restrictMate BimCat.bimMonoidalDagger (evMate (Sh.sh s).S.X.chiL) i')
    (restrictMate_unitary (d := BimCat.bimMonoidalDagger) _ (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he)
      hi' (Shores.extPadJoint_commR (R := R) (hV := hV) (act₀ := act₀) hD hr'))
    iso range pF (unitLeft_eq_id_of_iso (d := BimCat.bimMonoidalDagger) hi (Sh.sh s).S.M_supp)
    (unitRight_eq_id_of_iso (d := BimCat.bimMonoidalDagger) hi' (unitRight_Md hsd (Sh.sh s).S.M_supp)) lc' rc'

/-- **The padding at a shore with sub-pads restricts the padding at the shore** (left form), with the same
coordinates. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadJoint_restrictsL
    (hD : UnitCommutes z (Sh.sh s).S.X.DF.obj)
    (i : extRead act₀ Sh.read m' ⟶ (Sh.sh s).S.A.M) (hi : i ≫ BimCat.adj i = 𝟙 _)
    (hr : BimCat.adj i ≫ i = unitLeft z (Sh.sh s).S.A.M)
    (i' : extRead act₀ Sh.read h' ⟶ (Sh.sh s).S.A.Md) (hi' : i' ≫ BimCat.adj i' = 𝟙 _)
    (hr' : BimCat.adj i' ≫ i' = unitRight z (Sh.sh s).S.A.Md)
    (lc' : ∀ {A B : Words (extRead act₀ Sh.read)} {f g : A ⟶ B}, .letter m' ◁ f = .letter m' ◁ g → f = g)
    (rc' : ∀ {A B : Words (extRead act₀ Sh.read)} {f g : A ⟶ B}, f ▷ .letter h' = g ▷ .letter h' → f = g) :
    RestrictsL (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd)
      (Sh.extPadJoint R hV hp act₀ P pP s ι iso range pF hsd hD i hi hr i' hi' hr' lc' rc')
      (InducedCategory.homMk i : @Quiver.Hom (Words (extRead act₀ Sh.read)) _ (.letter m') (.letter (Sum.inl (.M s))))
      (InducedCategory.homMk i' :
        @Quiver.Hom (Words (extRead act₀ Sh.read)) _ (.letter h') (.letter (Sum.inl (.Md s)))) (𝟙 _) := by
  unfold Shores.extPadding Shores.extPadJoint
  exact wordPadding_restrictsL R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s))
    (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (m' := m') (h' := h') (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (evMate (Sh.sh s).S.X.chiL) (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
    (Sh.sh s).S.M_supp (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e) hi
    (Shores.extPadJoint_commL (R := R) (hV := hV) (act₀ := act₀) hD hr) hi'
    (Shores.extPadJoint_commR (R := R) (hV := hV) (act₀ := act₀) hD hr')
    (unitLeft_eq_id_of_iso (d := BimCat.bimMonoidalDagger) hi (Sh.sh s).S.M_supp)
    (unitRight_eq_id_of_iso (d := BimCat.bimMonoidalDagger) hi' (unitRight_Md hsd (Sh.sh s).S.M_supp)) lc' rc'

/-- **The padding at a shore with sub-pads restricts the padding at the shore** (right form). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadJoint_restrictsR
    (hD : UnitCommutes z (Sh.sh s).S.X.DF.obj)
    (i : extRead act₀ Sh.read m' ⟶ (Sh.sh s).S.A.M) (hi : i ≫ BimCat.adj i = 𝟙 _)
    (hr : BimCat.adj i ≫ i = unitLeft z (Sh.sh s).S.A.M)
    (i' : extRead act₀ Sh.read h' ⟶ (Sh.sh s).S.A.Md) (hi' : i' ≫ BimCat.adj i' = 𝟙 _)
    (hr' : BimCat.adj i' ≫ i' = unitRight z (Sh.sh s).S.A.Md)
    (lc' : ∀ {A B : Words (extRead act₀ Sh.read)} {f g : A ⟶ B}, .letter m' ◁ f = .letter m' ◁ g → f = g)
    (rc' : ∀ {A B : Words (extRead act₀ Sh.read)} {f g : A ⟶ B}, f ▷ .letter h' = g ▷ .letter h' → f = g) :
    RestrictsR (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd)
      (Sh.extPadJoint R hV hp act₀ P pP s ι iso range pF hsd hD i hi hr i' hi' hr' lc' rc')
      (InducedCategory.homMk i : @Quiver.Hom (Words (extRead act₀ Sh.read)) _ (.letter m') (.letter (Sum.inl (.M s))))
      (InducedCategory.homMk i' :
        @Quiver.Hom (Words (extRead act₀ Sh.read)) _ (.letter h') (.letter (Sum.inl (.Md s)))) (𝟙 _) := by
  unfold Shores.extPadding Shores.extPadJoint
  exact wordPadding_restrictsR R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s))
    (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (m' := m') (h' := h') (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (evMate (Sh.sh s).S.X.chiL) (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
    (Sh.sh s).S.M_supp (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e) hi
    (Shores.extPadJoint_commL (R := R) (hV := hV) (act₀ := act₀) hD hr) hi'
    (Shores.extPadJoint_commR (R := R) (hV := hV) (act₀ := act₀) hD hr')
    (unitLeft_eq_id_of_iso (d := BimCat.bimMonoidalDagger) hi (Sh.sh s).S.M_supp)
    (unitRight_eq_id_of_iso (d := BimCat.bimMonoidalDagger) hi' (unitRight_Md hsd (Sh.sh s).S.M_supp)) lc' rc'

end SymPlGH.Evaluation.Odd.Fine
