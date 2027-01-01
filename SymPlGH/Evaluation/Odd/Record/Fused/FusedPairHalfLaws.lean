module

public import SymPlGH.Evaluation.Odd.Record.HostPairCarrier
public import SymPlGH.Evaluation.Odd.Record.SideLetterActions
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedPairs
public import SymPlGH.Evaluation.Odd.Record.BlockCutModule

/-!
# The laws of the fused pair actions from the identities of their one-sided contractions

Lemmas 15.16 and 15.17.

A host passing letters as the passages of its two factors (`twoCable`) carries maps of each factor passing the letter
(`twoCable_pass_tensorHom`); a product or unit passing a letter returns over it by the reverse passages
(`revTwoCable_of_pass`, `rev_unit_of_pass`, `rev_cut_of_pass`); the square of a right action under the passage of a
host gives the square under its return (`back_square`).

For realized vacua the cut product of a block (`RecordVacua.cutMul`) passes every letter by the passages of its two
factors and the braided-opposite product is the self-crossing followed by it (`RecordVacua.rMop_eq_cutMul`); so the
braided-opposite product passes every letter by the passages of its two factors (`RecordVacua.rMop_pass`), and the
self-crossing is an involution (`RecordVacua.rX_rX`). A vacuum passing an action on a letter gives its square under the
passage (`pass_letter_left_of_vpasses`, `pass_letter_right_of_vpasses`).

A left action on one letter and a right action on another, satisfying after a cut the laws of modules for the
braided-opposite products of the blocks `i` and `j` with the cut units acting as the identity and the block cuts
absorbed (`RecordVacua.PlainContractLaws`), give the laws of the host carrier on the pair, when a projection of the
pair commutes with both: directly when the left action is on the first letter and the right one on the second
(`PlainContractLaws.hostPairLaws`), and through the half-passage over the first letter and the return over the second
when the left action is on the second letter and the right one on the first (`PlainContractLaws.farHostPairLaws`; the
two actions then commute through the involutive self-crossing). So the fused pair actions of both sides satisfy the
laws of the host carrier from one set of identities of the projected contractions `eSideR` (on `d`) and `eSideL` (on
`dᵛ`) (`RecordVacua.FusedContractLaws`, `RecordVacua.fused_hostPairLaws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure (cab twoCable whiskerLeft_tensorHom_cab)
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {H c : C}


/-- A map of the second host passing the letter passes the cable. -/
theorem twoCable_pass_whiskerLeft {p : H ⊗ c ⟶ c ⊗ H} {g : H ⟶ H} (hg : (g ▷ c) ≫ p = p ≫ (c ◁ g)) :
    ((H ◁ g) ▷ c) ≫ twoCable p p = twoCable p p ≫ (c ◁ (H ◁ g)) := by
  calc ((H ◁ g) ▷ c) ≫ twoCable p p
      = (α_ H H c).hom ≫ (H ◁ ((g ▷ c) ≫ p)) ≫ (α_ H c H).inv ≫ (p ▷ H) ≫ (α_ c H H).hom := by
        unfold twoCable; monoidal
    _ = (α_ H H c).hom ≫ (H ◁ p) ≫ ((α_ H c H).inv ≫ ((H ⊗ c) ◁ g) ≫ (p ▷ H)) ≫ (α_ c H H).hom := by
        rw [hg]; monoidal
    _ = (α_ H H c).hom ≫ (H ◁ p) ≫ ((α_ H c H).inv ≫ (p ▷ H) ≫ ((c ⊗ H) ◁ g)) ≫ (α_ c H H).hom := by
        rw [MonoidalCategory.whisker_exchange]
    _ = _ := by unfold twoCable; monoidal

/-- A map of the first host passing the letter passes the cable. -/
theorem twoCable_pass_whiskerRight {p : H ⊗ c ⟶ c ⊗ H} {f : H ⟶ H} (hf : (f ▷ c) ≫ p = p ≫ (c ◁ f)) :
    ((f ▷ H) ▷ c) ≫ twoCable p p = twoCable p p ≫ (c ◁ (f ▷ H)) := by
  calc ((f ▷ H) ▷ c) ≫ twoCable p p
      = (α_ H H c).hom ≫ ((f ▷ (H ⊗ c)) ≫ (H ◁ p)) ≫ (α_ H c H).inv ≫ (p ▷ H) ≫ (α_ c H H).hom := by
        unfold twoCable; monoidal
    _ = (α_ H H c).hom ≫ ((H ◁ p) ≫ (f ▷ (c ⊗ H))) ≫ (α_ H c H).inv ≫ (p ▷ H) ≫ (α_ c H H).hom := by
        rw [MonoidalCategory.whisker_exchange]
    _ = (α_ H H c).hom ≫ (H ◁ p) ≫ (α_ H c H).inv ≫ (((f ▷ c) ≫ p) ▷ H) ≫ (α_ c H H).hom := by
        monoidal
    _ = _ := by rw [hf]; unfold twoCable; monoidal

/-- **Two maps passing the letter pass the cable as their tensor product.** -/
theorem twoCable_pass_tensorHom {p : H ⊗ c ⟶ c ⊗ H} {f g : H ⟶ H} (hf : (f ▷ c) ≫ p = p ≫ (c ◁ f))
    (hg : (g ▷ c) ≫ p = p ≫ (c ◁ g)) : ((f ⊗ₘ g) ▷ c) ≫ twoCable p p = twoCable p p ≫ (c ◁ (f ⊗ₘ g)) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, Category.assoc, twoCable_pass_whiskerLeft hg,
    ← Category.assoc, twoCable_pass_whiskerRight hf, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]

/-- The reverse cable of a host back over a letter, for two hosts. -/
def revTwoCable (p' : c ⊗ H ⟶ H ⊗ c) : c ⊗ (H ⊗ H) ⟶ (H ⊗ H) ⊗ c :=
  (α_ c H H).inv ≫ (p' ▷ H) ≫ (α_ H c H).hom ≫ (H ◁ p') ≫ (α_ H H c).inv

/-- The reverse cable undoes the cable up to the projections. -/
theorem revTwoCable_twoCable {e : H ⟶ H} {p : H ⊗ c ⟶ c ⊗ H} {p' : c ⊗ H ⟶ H ⊗ c} (hp'p : p' ≫ p = c ◁ e) :
    revTwoCable p' ≫ twoCable p p = c ◁ (e ⊗ₘ e) := by
  calc revTwoCable p' ≫ twoCable p p
      = (α_ c H H).inv ≫ (p' ▷ H) ≫ (α_ H c H).hom ≫ (H ◁ (p' ≫ p)) ≫ (α_ H c H).inv ≫ (p ▷ H) ≫
          (α_ c H H).hom := by unfold revTwoCable twoCable; monoidal
    _ = (α_ c H H).inv ≫ (p' ▷ H) ≫ (((H ⊗ c) ◁ e) ≫ (p ▷ H)) ≫ (α_ c H H).hom := by rw [hp'p]; monoidal
    _ = (α_ c H H).inv ≫ (p' ▷ H) ≫ ((p ▷ H) ≫ ((c ⊗ H) ◁ e)) ≫ (α_ c H H).hom := by
        rw [MonoidalCategory.whisker_exchange]
    _ = (α_ c H H).inv ≫ ((p' ≫ p) ▷ H) ≫ ((c ⊗ H) ◁ e) ≫ (α_ c H H).hom := by monoidal
    _ = _ := by rw [hp'p, MonoidalCategory.tensorHom_def]; monoidal

/-- **A product passing a letter returns over it by the reverse passages of its factors.** -/
theorem revTwoCable_of_pass {e : H ⟶ H} {p : H ⊗ c ⟶ c ⊗ H} {p' : c ⊗ H ⟶ H ⊗ c} {A : H ⊗ H ⟶ H}
    (hp'p : p' ≫ p = c ◁ e) (hpp' : p ≫ p' = e ▷ c) (hAe : (e ⊗ₘ e) ≫ A = A) (hAe' : A ≫ e = A)
    (hA : (A ▷ c) ≫ p = twoCable p p ≫ (c ◁ A)) : (c ◁ A) ≫ p' = revTwoCable p' ≫ (A ▷ c) := by
  calc (c ◁ A) ≫ p' = (revTwoCable p' ≫ twoCable p p) ≫ (c ◁ A) ≫ p' := by
        rw [revTwoCable_twoCable hp'p, ← MonoidalCategory.whiskerLeft_comp_assoc, hAe]
    _ = revTwoCable p' ≫ (A ▷ c) ≫ p ≫ p' := by rw [Category.assoc, ← reassoc_of% hA]
    _ = _ := by rw [hpp', ← MonoidalCategory.comp_whiskerRight, hAe']

/-- **A cut passing a letter returns over it.** -/
theorem rev_cut_of_pass {e : H ⟶ H} {p : H ⊗ c ⟶ c ⊗ H} {p' : c ⊗ H ⟶ H ⊗ c} {Q : H ⟶ H}
    (hp'p : p' ≫ p = c ◁ e) (hpp' : p ≫ p' = e ▷ c) (heQ : e ≫ Q = Q) (hQe : Q ≫ e = Q)
    (hQ : (Q ▷ c) ≫ p = p ≫ (c ◁ Q)) : (c ◁ Q) ≫ p' = p' ≫ (Q ▷ c) := by
  calc (c ◁ Q) ≫ p' = p' ≫ p ≫ (c ◁ Q) ≫ p' := by
        rw [reassoc_of% hp'p, ← MonoidalCategory.whiskerLeft_comp_assoc, heQ]
    _ = p' ≫ (Q ▷ c) ≫ p ≫ p' := by rw [reassoc_of% hQ]
    _ = _ := by rw [hpp', ← MonoidalCategory.comp_whiskerRight, hQe]

variable {P : C}

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} (hX : X.RecordLaws)
include hX

/-- **A passage absorbs the projection of its vacuum on the output.** -/
theorem rP_e (v : X.V) (c : Fin R.letters) : X.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE v) = X.rP v c := by
  conv_lhs => rw [← hX.pass_supp c v]
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hX.e_idem, hX.pass_supp]

/-- **A passage absorbs the projection of its vacuum on the input.** -/
theorem e_rP (v : X.V) (c : Fin R.letters) : (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c = X.rP v c := by
  conv_lhs => rw [← hX.pass_supp c v]
  rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hX.e_idem, hX.pass_supp]

/-! ### The passages of the vacua on the opened words -/

/-- **A block cut lies above the projection of its vacuum.** -/
theorem e_rQ (v : X.V) (i : X.ι v) : X.rE v ≫ X.rQ v i = X.rQ v i := by
  have h := congrArg (wordDagger laws).adjoint (hX.Q_supp v i)
  rwa [(wordDagger laws).adjoint_comp, hX.Q_adj, hX.e_adj] at h

/-- The reverse passage absorbs the projection of its vacuum on the input. -/
theorem e_rPd (v : X.V) (c : Fin R.letters) :
    ((⟨[c]⟩ : WordCat laws) ◁ X.rE v) ≫ (wordDagger laws).adjoint (X.rP v c) =
      (wordDagger laws).adjoint (X.rP v c) := by
  have h := congrArg (wordDagger laws).adjoint (rP_e hX v c)
  rwa [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerLeft, hX.e_adj] at h

/-- The reverse passage absorbs the projection of its vacuum on the output. -/
theorem rPd_e (v : X.V) (c : Fin R.letters) :
    (wordDagger laws).adjoint (X.rP v c) ≫ (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) =
      (wordDagger laws).adjoint (X.rP v c) := by
  have h := congrArg (wordDagger laws).adjoint (e_rP hX v c)
  rwa [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerRight, hX.e_adj] at h

omit hX in
/-- **The cut product of a block**: the product between the block cuts. -/
abbrev cutMul (v : X.V) (i : X.ι v) : X.rH v ⊗ X.rH v ⟶ X.rH v := (X.rQ v i ⊗ₘ X.rQ v i) ≫ X.rM v ≫ X.rQ v i

omit hX in
/-- **The braided-opposite product is the self-crossing followed by the cut product.** -/
theorem rMop_eq_cutMul (v : X.V) (i : X.ι v) : ExteriorActions.rMop X v i = X.rX v v ≫ X.cutMul v i := by
  rw [ExteriorActions.rMop, wordRd_mopR]

/-- **The cut product passes a letter by the passages of its two factors.** -/
theorem cutMul_pass (v : X.V) (i : X.ι v) (c : Fin R.letters) :
    (X.cutMul v i ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
      twoCable (X.rP v c) (X.rP v c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.cutMul v i) := by
  have hM : (X.rM v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
      twoCable (X.rP v c) (X.rP v c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rM v) := by
    rw [hX.pass_mul]
    unfold twoCable
    simp only [Category.assoc]
  simp only [cutMul, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hX.pass_cut, reassoc_of% hM, ← Category.assoc, twoCable_pass_tensorHom (hX.pass_cut c v i) (hX.pass_cut c v i),
    Category.assoc]

/-- **The cut unit of a block passes a letter as the unit.** -/
theorem cutUnit_pass (v : X.V) (i : X.ι v) (c : Fin R.letters) :
    ((X.rU v ≫ X.rQ v i) ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
      (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫
        ((⟨[c]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) := by
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hX.pass_cut, ← Category.assoc, hX.pass_unit,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

/-- **The self-crossing of a vacuum is its own inverse through the projection.** -/
theorem rX_e_rX (v : X.V) : X.rX v v ≫ (X.rE v ▷ X.rH v) ≫ X.rX v v = X.rE v ⊗ₘ X.rE v := by
  have h1 : X.rX v v ≫ (X.rE v ▷ X.rH v) = X.rX v v := by
    conv_lhs => rw [← hX.self_supp v]
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, hX.e_idem, Category.comp_id, hX.self_supp]
  rw [reassoc_of% h1, hX.cross_inv]

/-! ### The squares of the one-letter actions passed by a vacuum -/

/-- **The square of a left action on a letter passed by a vacuum** (Lemma 15.17): when `w` passes the action and
the action absorbs the projection of its vacuum, the passage of `w` through the letter after the action is the
crossing of `w` with the host and its passage through the letter, followed by the action. -/
theorem pass_letter_left_of_vpasses (w v : X.V) {x : Fin R.letters}
    {l : X.rH v ⊗ (⟨[x]⟩ : WordCat laws) ⟶ ⟨[x]⟩}
    (pl : X.VPasses w (u := X.host v ++ [x]) (u' := [x]) l)
    (he : (X.rE v ▷ (⟨[x]⟩ : WordCat laws)) ≫ l = l) :
    (X.rH w ◁ l) ≫ X.rP w x =
      (α_ _ _ _).inv ≫ (X.rX w v ▷ (⟨[x]⟩ : WordCat laws)) ≫ (α_ _ _ _).hom ≫ (X.rH v ◁ X.rP w x) ≫
        (α_ _ _ _).inv ≫ (l ▷ X.rH w) := by
  have hY := vacuaOfLaws_laws hX
  have h1 := ExteriorActions.wcable_one_letter hX w x
  have hc : cab (X.rX w v) (X.rP w x) =
      (X.rH w ◁ (X.rE v ▷ (⟨[x]⟩ : WordCat laws))) ≫ wcable laws (X.rE w) (fun c => X.rP w c) (X.host v ++ [x]) := by
    have e := whiskerLeft_tensorHom_cab (X.rE v) (𝟙 (⟨[x]⟩ : WordCat laws))
      (wcable laws (X.rE w) (fun c => X.rP w c) (X.host v)) (X.rP w x)
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.tensorHom_id] at e
    rw [show X.rX w v = _ from wordRd_vcross' hY w v, ← e, ← h1, wcable_append_vac hX w]
  calc (X.rH w ◁ l) ≫ X.rP w x
      = (X.rH w ◁ (X.rE v ▷ (⟨[x]⟩ : WordCat laws))) ≫ (X.rH w ◁ l) ≫
          wcable laws (X.rE w) (fun c => X.rP w c) [x] := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, he, h1]
    _ = cab (X.rX w v) (X.rP w x) ≫ (l ▷ X.rH w) := by
        unfold VPasses at pl
        rw [pl, hc, Category.assoc]
    _ = _ := by unfold cab; simp only [Category.assoc]

/-- **The square of a right action on a letter passed by a vacuum** (Lemma 15.17). -/
theorem pass_letter_right_of_vpasses (w v : X.V) {y : Fin R.letters}
    {r : (⟨[y]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[y]⟩}
    (pr : X.VPasses w (u := [y] ++ X.host v) (u' := [y]) r)
    (he : ((⟨[y]⟩ : WordCat laws) ◁ X.rE v) ≫ r = r) :
    (X.rH w ◁ r) ≫ X.rP w y =
      (α_ _ _ _).inv ≫ (X.rP w y ▷ X.rH v) ≫ (α_ _ _ _).hom ≫ ((⟨[y]⟩ : WordCat laws) ◁ X.rX w v) ≫
        (α_ _ _ _).inv ≫ (r ▷ X.rH w) := by
  have hY := vacuaOfLaws_laws hX
  have h1 := ExteriorActions.wcable_one_letter hX w y
  have hc : cab (X.rP w y) (X.rX w v) =
      (X.rH w ◁ ((⟨[y]⟩ : WordCat laws) ◁ X.rE v)) ≫ wcable laws (X.rE w) (fun c => X.rP w c) ([y] ++ X.host v) := by
    have e := whiskerLeft_tensorHom_cab (𝟙 (⟨[y]⟩ : WordCat laws)) (X.rE v) (X.rP w y)
      (wcable laws (X.rE w) (fun c => X.rP w c) (X.host v))
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.id_tensorHom] at e
    rw [show X.rX w v = _ from wordRd_vcross' hY w v, ← e, ← h1, wcable_append_vac hX w]
  calc (X.rH w ◁ r) ≫ X.rP w y
      = (X.rH w ◁ ((⟨[y]⟩ : WordCat laws) ◁ X.rE v)) ≫ (X.rH w ◁ r) ≫
          wcable laws (X.rE w) (fun c => X.rP w c) [y] := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, he, h1]
    _ = cab (X.rP w y) (X.rX w v) ≫ (r ▷ X.rH w) := by
        unfold VPasses at pr
        rw [pr, hc, Category.assoc]
    _ = _ := by unfold cab; simp only [Category.assoc]

/-! ### The laws of the one-letter actions -/

omit hX in
/-- **The laws of the plain one-sided actions** (Lemma 15.17), after a cut `κ`: the left action `KL` of
the host on the letter `x` is a module for the braided-opposite product of the block `i` and the block cut is
absorbed; the right action `KR` on the letter `y` likewise for the block `j`. The cut units act as the identity only
on the selected pieces, and enter with the projection of the pair. -/
structure PlainContractLaws (κ : ∀ Y : WordCat laws, Y ⟶ Y) (v : X.V) (i j : X.ι v) (x y : Fin R.letters)
    (KL : X.rH v ⊗ (⟨[x]⟩ : WordCat laws) ⟶ ⟨[x]⟩) (KR : (⟨[y]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[y]⟩) : Prop where
  mul_left : κ _ ≫ (ExteriorActions.rMop X v i ▷ (⟨[x]⟩ : WordCat laws)) ≫ KL =
    κ _ ≫ (α_ _ _ _).hom ≫ (X.rH v ◁ KL) ≫ KL
  cut_left : κ _ ≫ (X.rQ v i ▷ (⟨[x]⟩ : WordCat laws)) ≫ KL = κ _ ≫ KL
  mul_right : κ _ ≫ ((⟨[y]⟩ : WordCat laws) ◁ ExteriorActions.rMop X v j) ≫ KR =
    κ _ ≫ (α_ _ _ _).inv ≫ (KR ▷ X.rH v) ≫ KR
  cut_right : κ _ ≫ ((⟨[y]⟩ : WordCat laws) ◁ X.rQ v j) ≫ KR = κ _ ≫ KR

omit hX in
/-- **The laws of the host carrier from the laws of the one-letter actions** (Lemma 15.17): a
left action on the first letter of a pair and a right action on its second letter satisfying the plain laws after
the cut, with a projection of the pair commuting with both after the cut and on whose range the cut units act as the
identity after the cut, satisfy the laws of the host carrier; the two actions commute, acting on different letters. -/
theorem PlainContractLaws.hostPairLaws {κ : ∀ Y : WordCat laws, Y ⟶ Y} (hκ : CentralCutFamily κ) {v : X.V}
    {i j : X.ι v} {x y : Fin R.letters} {KL : X.rH v ⊗ (⟨[x]⟩ : WordCat laws) ⟶ ⟨[x]⟩}
    {KR : (⟨[y]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[y]⟩} (hc : X.PlainContractLaws κ v i j x y KL KR)
    {Pc : (⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩ ⟶ (⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩}
    (hrl : κ _ ≫ (X.rH v ◁ Pc) ≫ pairL KL (⟨[y]⟩ : WordCat laws) = κ _ ≫ pairL KL (⟨[y]⟩ : WordCat laws) ≫ Pc)
    (hrr : κ _ ≫ (Pc ▷ X.rH v) ≫ pairR (⟨[x]⟩ : WordCat laws) KR = κ _ ≫ pairR (⟨[x]⟩ : WordCat laws) KR ≫ Pc)
    (hul : κ _ ≫ Pc ≫ (λ_ _).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ _) ≫ pairL KL (⟨[y]⟩ : WordCat laws) = κ _ ≫ Pc)
    (hur : κ _ ≫ Pc ≫ (ρ_ _).inv ≫ (_ ◁ (X.rU v ≫ X.rQ v j)) ≫ pairR (⟨[x]⟩ : WordCat laws) KR = κ _ ≫ Pc) :
    X.HostPairLaws (P := (⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩) κ v i j (pairL KL (⟨[y]⟩ : WordCat laws))
      (pairR (⟨[x]⟩ : WordCat laws) KR) Pc where
  cut_left := pairL_cut hκ hc.cut_left
  cut_right := pairR_cut hκ hc.cut_right
  mul_left := pairL_mul hκ hc.mul_left
  unit_left := hul
  mul_right := pairR_mul hκ hc.mul_right
  unit_right := hur
  comm := congrArg (κ _ ≫ ·) pairL_pairR_comm
  reader_left := hrl
  reader_right := hrr

/-! ### The far actions: through the passage over the other letter -/

/-- **The self-crossing absorbs the projection of its vacuum on the right.** -/
theorem rX_e (v : X.V) : X.rX v v ≫ (X.rE v ▷ X.rH v) = X.rX v v := by
  conv_lhs => rw [← hX.self_supp v]
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, hX.e_idem, Category.comp_id, hX.self_supp]

/-- **The self-crossing absorbs the projections of its vacuum on the left.** -/
theorem e_rX (v : X.V) : (X.rE v ⊗ₘ X.rE v) ≫ X.rX v v = X.rX v v := by
  conv_lhs => rw [← hX.self_supp v]
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hX.e_idem, hX.self_supp]

/-- **The self-crossing is an involution.** -/
theorem rX_rX (v : X.V) : X.rX v v ≫ X.rX v v = X.rE v ⊗ₘ X.rE v := by
  rw [← rX_e_rX hX v, reassoc_of% (rX_e hX v)]

/-- **The braided-opposite product passes a letter by the passages of its two factors.** -/
theorem rMop_pass (v : X.V) (i : X.ι v) (c : Fin R.letters) :
    (ExteriorActions.rMop X v i ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
      (α_ (X.rH v) (X.rH v) (⟨[c]⟩ : WordCat laws)).hom ≫ (X.rH v ◁ X.rP v c) ≫
        (α_ (X.rH v) (⟨[c]⟩ : WordCat laws) (X.rH v)).inv ≫ (X.rP v c ▷ X.rH v) ≫
          (α_ (⟨[c]⟩ : WordCat laws) (X.rH v) (X.rH v)).hom ≫
            ((⟨[c]⟩ : WordCat laws) ◁ ExteriorActions.rMop X v i) := by
  have h1 := cutMul_pass hX v i c
  unfold twoCable at h1
  have h2 := hX.pass_braid c v v
  simp only [Category.assoc] at h1 h2
  rw [rMop_eq_cutMul, MonoidalCategory.comp_whiskerRight, Category.assoc, h1]
  simp only [← Category.assoc] at h2 ⊢
  rw [h2]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- **The braided-opposite product absorbs the projections of its vacuum.** -/
theorem e_rMop (v : X.V) (i : X.ι v) :
    (X.rE v ⊗ₘ X.rE v) ≫ ExteriorActions.rMop X v i = ExteriorActions.rMop X v i := by
  rw [rMop_eq_cutMul, ← Category.assoc, e_rX hX]

/-- The right one-letter action at a slot is absorbed by the support projection on its output. -/
theorem rMop_e (v : X.V) (i : X.ι v) : ExteriorActions.rMop X v i ≫ X.rE v = ExteriorActions.rMop X v i := by
  simp only [rMop_eq_cutMul, cutMul, Category.assoc, hX.Q_supp]

/-- **The laws of the host carrier from the laws of the one-letter actions through the passages** (Lemma 15.17): on a
pair `x ⊗ y`, the host passing `x` and acting on `y` from the left by `Ky`, and returning
over `y` and acting on `x` from the right by `Kx`, satisfy the laws of the host carrier after the cut when `Ky` and
`Kx` satisfy the plain laws after the cut, absorb the projection of the vacuum and are passed by it, and a projection
of the pair commutes with both after the cut; the two actions commute through the involutive self-crossing. -/
theorem PlainContractLaws.farHostPairLaws {κ : ∀ Y : WordCat laws, Y ⟶ Y} (hκ : CentralCutFamily κ) {v : X.V}
    {i j : X.ι v} {x y : Fin R.letters} {Ky : X.rH v ⊗ (⟨[y]⟩ : WordCat laws) ⟶ ⟨[y]⟩}
    {Kx : (⟨[x]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[x]⟩} (hc : X.PlainContractLaws κ v i j y x Ky Kx)
    (pKy : X.VPasses v (u := X.host v ++ [y]) (u' := [y]) Ky)
    (pKx : X.VPasses v (u := [x] ++ X.host v) (u' := [x]) Kx)
    (heKy : (X.rE v ▷ (⟨[y]⟩ : WordCat laws)) ≫ Ky = Ky) (heKx : ((⟨[x]⟩ : WordCat laws) ◁ X.rE v) ≫ Kx = Kx)
    {Pc : (⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩ ⟶ (⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩}
    (hrl : κ _ ≫ (X.rH v ◁ Pc) ≫ passAct (X.rP v x) Ky = κ _ ≫ passAct (X.rP v x) Ky ≫ Pc)
    (hrr : κ _ ≫ (Pc ▷ X.rH v) ≫ backAct ((wordDagger laws).adjoint (X.rP v y)) Kx =
      κ _ ≫ backAct ((wordDagger laws).adjoint (X.rP v y)) Kx ≫ Pc)
    (hul : κ _ ≫ Pc ≫ (λ_ _).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ _) ≫ passAct (X.rP v x) Ky = κ _ ≫ Pc)
    (hur : κ _ ≫ Pc ≫ (ρ_ _).inv ≫ (_ ◁ (X.rU v ≫ X.rQ v j)) ≫ backAct ((wordDagger laws).adjoint (X.rP v y)) Kx =
      κ _ ≫ Pc) :
    X.HostPairLaws (P := (⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩) κ v i j (passAct (X.rP v x) Ky)
      (backAct ((wordDagger laws).adjoint (X.rP v y)) Kx) Pc := by
  have hM' : ((⟨[y]⟩ : WordCat laws) ◁ ExteriorActions.rMop X v j) ≫ (wordDagger laws).adjoint (X.rP v y) =
      (α_ _ _ _).inv ≫ ((wordDagger laws).adjoint (X.rP v y) ▷ X.rH v) ≫ (α_ _ _ _).hom ≫
        (X.rH v ◁ (wordDagger laws).adjoint (X.rP v y)) ≫ (α_ _ _ _).inv ≫
          (ExteriorActions.rMop X v j ▷ (⟨[y]⟩ : WordCat laws)) := by
    have h := revTwoCable_of_pass (hX.pass_unitary' y v) (hX.pass_unitary y v) (e_rMop hX v j) (rMop_e hX v j)
      (by have h0 := rMop_pass hX v j y; unfold twoCable; simpa only [Category.assoc] using h0)
    unfold revTwoCable at h
    simpa only [Category.assoc] using h
  have hcR : ((⟨[y]⟩ : WordCat laws) ◁ X.rQ v j) ≫ (wordDagger laws).adjoint (X.rP v y) =
      (wordDagger laws).adjoint (X.rP v y) ≫ (X.rQ v j ▷ (⟨[y]⟩ : WordCat laws)) :=
    rev_cut_of_pass (hX.pass_unitary' y v) (hX.pass_unitary y v) (e_rQ hX v j) (hX.Q_supp v j) (hX.pass_cut y v j)
  have hKx := pass_letter_right_of_vpasses hX v v pKx heKx
  have hKy := back_square_left (pass_letter_left_of_vpasses hX v v pKy heKy) (hX.pass_unitary y v)
    (hX.pass_unitary' y v) (rX_rX hX v) (rX_e hX v) heKy (e_rPd hX v y) (rPd_e hX v y)
  exact
    { cut_left := passAct_cut hκ (hX.pass_cut x v i) hc.cut_left
      cut_right := backAct_cut hκ hcR hc.cut_right
      mul_left := passAct_mul hκ (rMop_pass hX v i x) hc.mul_left
      unit_left := hul
      mul_right := backAct_mul hκ hM' hc.mul_right
      unit_right := hur
      comm := congrArg (κ _ ≫ ·) (passAct_backAct_comm hKx hKy)
      reader_left := hrl
      reader_right := hrr }

/-! ### The fused pair actions -/

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
