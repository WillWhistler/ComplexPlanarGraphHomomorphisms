module

public import SymPlGH.Decision.Compile.Bal.OddCol.CarryFlat
public import SymPlGH.Decision.Compile.Bal.OddCol.GradMems2
public import SymPlGH.Decision.Compile.Bal.OddCol.NatInputs

/-!
# The membership maps of carried graded checks (Section 44)

Section 44 (the outside actions, the wraps of the generating arrows and the second cup, the
check at the object of a code, the overlap comparisons and the range projections of the input
letters), completeness direction. The membership maps of a grading letter (`letMapsG`), of the check of a legal
rule (`nMapsG`), of an overlap (`ovlMapsG`) and of an input letter (`ansMapsG`) are defined over any family of
generators on the letters of the balanced data; those of a graded table are these lists at its graded checks and
input letters (`GradTab.letMapsAt_eq`, `GradTab.nMapsAt_eq`, `GradTab.ovlMapsOf_eq`, `GradTab.ansMapsAt_eq`), and
they do not change when the generators are replaced by an equal family (`letMapsG_ofGens`, `nMapsG_ofGens`,
`ovlMapsG_ofGens`, `ansMapsG_ofGens`). At graded checks and input letters carried along a word functor, every listed
map is the carried map of a map between the same words of the source (`letMapsG_carried`, `nMapsG_carried`,
`ovlMapsG_carried`, `ansMapsG_carried`), when the listed generators are carried.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v u' v'

/-! ### The membership lists over any family of generators -/

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {G' : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl (extR G R D z O) (extD G R D z O)) X ⟶
    real (gl (extR G R D z O) (extD G R D z O)) Y)}

local notation "GL" => gl (extR G R D z O) (extD G R D z O)
local notation "dB" => BalObj.monoidalDagger (extA G R D z O)

variable (G R D z O Gs) in
/-- **The membership maps of a grading letter** over any family of generators (Section 44): the blocks of the
outside actions at the unit and at the letters, of the wraps of the listed generators between the presented wraps of
the right-nested words, and of the second cup. -/
def letMapsG (a : GLetS (d := BalObj.monoidalDagger (extA G R D z O)) G') : List (MemMap G R D z O) :=
  memMapsG G R D z O (A := a.W.unit.obj.tensor a.W.unit.obj) (B := a.W.unit.obj)
      (fun p => Real.sqrt (a.W.unit.w p.1) * Real.sqrt (a.W.unit.w p.2))
      (fun u => Real.sqrt (a.W.unit.w u)) (a.g.rho (𝟙_ _)) ++
    memMapsG G R D z O (A := a.W.unit.obj.tensor a.W.unit.obj) (B := a.W.unit.obj)
      (fun p => Real.sqrt (a.W.unit.w p.1) * Real.sqrt (a.W.unit.w p.2))
      (fun u => Real.sqrt (a.W.unit.w u)) (a.g.ell (𝟙_ _)) ++
    (Finset.univ : Finset (Bool ⊕ κ)).toList.flatMap (fun x =>
      memMapsG G R D z O (A := (a.W.letter x).obj.tensor a.W.unit.obj) (B := (a.W.letter x).obj)
        (fun p => Real.sqrt ((a.W.letter x).w p.1) * Real.sqrt (a.W.unit.w p.2))
        (fun u => Real.sqrt ((a.W.letter x).w u)) (a.g.rho (GL x)) ++
      memMapsG G R D z O (A := a.W.unit.obj.tensor (a.W.letter x).obj) (B := (a.W.letter x).obj)
        (fun p => Real.sqrt (a.W.unit.w p.1) * Real.sqrt ((a.W.letter x).w p.2))
        (fun u => Real.sqrt ((a.W.letter x).w u)) (a.g.ell (GL x))) ++
    (extGens G R D z O Gs).flatMap (fun g =>
      memMapsG G R D z O (A := (a.W.wp a.hW (rnest (leaves g.1))).1.obj)
        (B := (a.W.wp a.hW (rnest (leaves g.2.1))).1.obj)
        (GradAll.wpS a.W a.hW (leaves g.1)) (GradAll.wpS a.W a.hW (leaves g.2.1))
        (a.g.Fm (toNest GL g.1).inv ≫ a.g.Fm g.2.2 ≫ a.g.Fm (toNest GL g.2.1).hom)) ++
    memMapsG G R D z O (A := PObj.ofWord _ .empty) (B := a.W.unit.obj) (fun _ => 1)
      (fun u => Real.sqrt (a.W.unit.w u)) (a.cupR ≫ a.g.s ◁ (λ_ a.g.sb).inv)

variable (G R D z O) in
/-- **The membership maps of the check of a legal rule** at the object of a code, over any family of generators
(Section 44): the blocks of `N_r(X)` between the presented wraps of `X` through the two strings with `B_r`. -/
def nMapsG {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := BalObj.monoidalDagger (extA G R D z O)) G')
    (Rs : GRules ltr) (x : Rule Φ.n) (h : x.Legal Φ) (c : ℕ) : List (MemMap G R D z O) :=
  memMapsG G R D z O
    (A := (flatW ltr (x.lhs Φ) (PObj.ofWord (genWordCat dB G') (codeWord G R D z c))).obj.tensor (Rs.B x h))
    (B := (Rs.B x h).tensor (flatW ltr x.rhs (PObj.ofWord (genWordCat dB G') (codeWord G R D z c))).obj)
    (fun p => GradAll.fwS ltr (PObj.ofWord (genWordCat dB G') (codeWord G R D z c)) (fun _ => 1) (x.lhs Φ) p.1 *
      Real.sqrt ((Rs.B x h).w p.2))
    (fun p => Real.sqrt ((Rs.B x h).w p.1) *
      GradAll.fwS ltr (PObj.ofWord (genWordCat dB G') (codeWord G R D z c)) (fun _ => 1) x.rhs p.2)
    ((Rs.rd x h).N (real GL (codeWord G R D z c)))

variable (G R D z O) in
/-- **The membership maps of an overlap** over any family of generators Lemma 44.1: the blocks of the bent map of
`M^† L` between the presentations of the objects of the two complete reductions. -/
def ovlMapsG {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := BalObj.monoidalDagger (extA G R D z O)) G'}
    (Rs : GRules ltr) (dd : OvlDec Φ) : List (MemMap G R D z O) :=
  memMapsG G R D z O (A := (GradRd.flatPath Rs (SPath.step dd.s₂ dd.J)).obj)
    (B := (GradRd.flatPath Rs (SPath.step dd.s₁ dd.H)).obj.tensor (GradRd.flatPv ltr dd.H.last).obj)
    (GradAll.pathS Rs (SPath.step dd.s₂ dd.J))
    (fun p => GradAll.pathS Rs (SPath.step dd.s₁ dd.H) p.1 * GradAll.pvS ltr dd.H.last p.2)
    ((Spaces.Graded.strS ltr dd.H.last).bend
      ((dB).adjoint ((SPath.step dd.s₂ dd.J).mapTo Rs dd.hJ) ≫ (SPath.step dd.s₁ dd.H).mapTo Rs rfl))

variable (G R D z O) in
/-- **The membership maps of the projection check of an input letter** over any family of generators (Section 44):
the blocks of the bent range projection of `e_Z` between `A_Z` and `A_Z` with the presentation of `V V̄`. -/
def ansMapsG {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := BalObj.monoidalDagger (extA G R D z O)) G')
    (A : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) G')) (v : List (GLetter Φ.n))
    {Z : BalObj (extA G R D z O)} (e : Z ⟶ A.X ⊗ (Spaces.Graded.strS ltr v).V) : List (MemMap G R D z O) :=
  memMapsG G R D z O (A := A) (B := A.tensor (GradRd.flatPv ltr v).obj) (fun u => Real.sqrt (A.w u))
    (fun p => Real.sqrt (A.w p.1) * GradAll.pvS ltr v p.2)
    ((Spaces.Graded.strS ltr v).bend ((dB).adjoint e ≫ e))

namespace GradTab

variable (T : GradTab G R D z O Gs)

/-- The maps of a grading letter in the carried table are the general letter maps `letMapsG`. -/
theorem letMapsAt_eq (a : GLetter T.gc.Φ.n) : T.letMapsAt a = letMapsG G R D z O Gs (T.gc.ltr a) := rfl

/-- The maps `N` of a legal rule in the carried table are the general maps `nMapsG`. -/
theorem nMapsAt_eq (x : Rule T.gc.Φ.n) (h : x.Legal T.gc.Φ) (c : ℕ) :
    T.nMapsAt x h c = nMapsG G R D z O T.gc.ltr T.gc.Rs x h c := rfl

/-- The maps of a critical overlap in the carried table are the general overlap maps `ovlMapsG`. -/
theorem ovlMapsOf_eq (dd : OvlDec T.gc.Φ) : T.ovlMapsOf dd = ovlMapsG G R D z O T.gc.Rs dd := rfl

/-- The maps of an input letter in the carried table are the general input maps `ansMapsG`. -/
theorem ansMapsAt_eq (i : T.inp.ι) :
    T.ansMapsAt i = ansMapsG G R D z O T.gc.ltr (T.inp.A i) (T.inp.v i) (T.inp.e i) := rfl

end GradTab

section OfGens

variable {G₁ G₂ : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl (extR G R D z O) (extD G R D z O)) X ⟶
  real (gl (extR G R D z O) (extD G R D z O)) Y)}

/-- The membership maps of a grading letter do not change over an equal family of generators. -/
theorem letMapsG_ofGens (h : G₁ = G₂) (a : GLetS (d := BalObj.monoidalDagger (extA G R D z O)) G₁) :
    letMapsG G R D z O Gs (a.ofGens h) = letMapsG G R D z O Gs a := by
  subst h; rfl

/-- The membership maps of the check do not change over an equal family of generators. -/
theorem nMapsG_ofGens (h : G₁ = G₂) {Φ : Factors}
    {ltr : GLetter Φ.n → GLetS (d := BalObj.monoidalDagger (extA G R D z O)) G₁} (Rs : GRules ltr) (x : Rule Φ.n)
    (hx : x.Legal Φ) (c : ℕ) :
    nMapsG G R D z O (fun a => (ltr a).ofGens h) (Rs.ofGens h) x hx c = nMapsG G R D z O ltr Rs x hx c := by
  subst h; rfl

/-- The membership maps of an overlap do not change over an equal family of generators. -/
theorem ovlMapsG_ofGens (h : G₁ = G₂) {Φ : Factors}
    {ltr : GLetter Φ.n → GLetS (d := BalObj.monoidalDagger (extA G R D z O)) G₁} (Rs : GRules ltr)
    (dd : OvlDec Φ) : ovlMapsG G R D z O (Rs.ofGens h) dd = ovlMapsG G R D z O Rs dd := by
  subst h; rfl

/-- The membership maps of an input letter do not change over an equal family of generators. -/
theorem ansMapsG_ofGens (h : G₁ = G₂) {gc : GradedChecks (d := BalObj.monoidalDagger (extA G R D z O)) G₁}
    (inp : GradedInputs G₁ gc) (i : inp.ι) :
    ansMapsG G R D z O (gc.ofGens h).ltr ((inp.ofGens h).A i) ((inp.ofGens h).v i) ((inp.ofGens h).e i) =
      ansMapsG G R D z O gc.ltr (inp.A i) (inp.v i) (inp.e i) := by
  subst h; rfl

/-- The blocks of the objects `B_r` do not change over an equal family of generators. -/
theorem blockMapsG_ofGens_B (h : G₁ = G₂) {Φ : Factors}
    {ltr : GLetter Φ.n → GLetS (d := BalObj.monoidalDagger (extA G R D z O)) G₁} (Rs : GRules ltr) (r : Rule Φ.n)
    (hr : r.Legal Φ) {Q : MemMap G R D z O → Prop}
    (hB : ∀ s, ∀ μ ∈ blockMapsG G R D z O (P := Rs.B r hr) s, Q μ) :
    ∀ s, ∀ μ ∈ blockMapsG G R D z O (P := (Rs.ofGens h).B r hr) s, Q μ := by
  subst h; exact hB

end OfGens

end Generic

/-! ### Carried membership lists -/

section Carried

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {C₀ : Type u'} [Category.{v'} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {d₀ : MonoidalDagger C₀}
  {Nm : Type} {V : Nm → C₀} {W : Nm → BalObj (extA G R D z O)} {R₀ : κ → C₀} {D₀ : Bool → C₀}
  {Ψ : WordFunctor d₀ (BalObj.monoidalDagger (extA G R D z O)) V W} {ix : Bool ⊕ κ → Nm}
  {hV : ∀ x, V (ix x) = gl R₀ D₀ x} {hW : ∀ x, W (ix x) = gl (extR G R D z O) (extD G R D z O) x}
  {G₀ : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl R₀ D₀) X ⟶ real (gl R₀ D₀) Y)}
  {gc : GradedChecks (d := d₀) G₀} (nc : ChecksNames V gc)

/-- **A carried generator is carried.** -/
theorem carriedW_of_mem_mapGens {X Y : Word (Bool ⊕ κ)}
    {f : real (gl (extR G R D z O) (extD G R D z O)) X ⟶ real (gl (extR G R D z O) (extD G R D z O)) Y}
    (hf : f ∈ mapGens Ψ ix hV hW G₀ X Y) : CarriedW Ψ ix hV hW f := by
  obtain ⟨f₀, -, rfl⟩ := hf
  exact carriedW_mapA f₀

/-- **Listed generators that are the carried generators are carried.** -/
theorem carried_of_listed {L : List (Σ X Y : Word (Bool ⊕ κ), real (gl (extR G R D z O) (extD G R D z O)) X ⟶
      real (gl (extR G R D z O) (extD G R D z O)) Y)} (h : mapGens Ψ ix hV hW G₀ = listedGens L) :
    ∀ g ∈ L, CarriedW Ψ ix hV hW g.2.2 := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have hm : L[i].2.2 ∈ listedGens L L[i].1 L[i].2.1 := ⟨i, hi, rfl⟩
  rw [← h] at hm
  exact carriedW_of_mem_mapGens hm

/-- **The listed membership maps of a carried grading letter are carried** (Section 44), when the listed generators
are carried. -/
theorem letMapsG_carried (hgens : ∀ g ∈ extGens G R D z O Gs, CarriedW Ψ ix hV hW g.2.2) (a : GLetter gc.Φ.n) :
    ∀ μ ∈ letMapsG G R D z O Gs ((nc.mapC Ψ ix hV hW).ltr a), CarriedW Ψ ix hV hW μ.2.2 := by
  intro μ hμ
  have cU := PObj.Corr.mapW Ψ ix hV hW (gc.ltr a).W.unit.obj
    (NPair.wrap Ψ (ltrNs gc.ltr nc.s nc.hs a) (ltrNsb gc.ltr nc.sb nc.hsb a) (NPair.unit V W))
  have cL := fun l => PObj.Corr.mapW Ψ ix hV hW ((gc.ltr a).W.letter l).obj
    (NPair.wrap Ψ (ltrNs gc.ltr nc.s nc.hs a) (ltrNsb gc.ltr nc.sb nc.hsb a) (NPair.word V W ix hV hW (.letter l)))
  simp only [letMapsG, List.mem_append, List.mem_flatMap] at hμ
  rcases hμ with ((((h | h) | ⟨x, -, h | h⟩) | ⟨g, hg, h⟩) | h)
  · exact (PObj.Corr.toPCorr (cU.tensor cU)).memMapsG_carried (PObj.Corr.toPCorr cU) _ _
      (Grading.mapW_rho (Ψ := Ψ) (ltrNs gc.ltr nc.s nc.hs a) (ltrNsb gc.ltr nc.sb nc.hsb a) (NPair.unit V W)).symm
      μ h
  · exact (PObj.Corr.toPCorr (cU.tensor cU)).memMapsG_carried (PObj.Corr.toPCorr cU) _ _
      (Grading.mapW_ell (Ψ := Ψ) (ltrNs gc.ltr nc.s nc.hs a) (ltrNsb gc.ltr nc.sb nc.hsb a) (NPair.unit V W)).symm
      μ h
  · exact (PObj.Corr.toPCorr ((cL x).tensor cU)).memMapsG_carried (PObj.Corr.toPCorr (cL x)) _ _
      (Grading.mapW_rho (Ψ := Ψ) (ltrNs gc.ltr nc.s nc.hs a) (ltrNsb gc.ltr nc.sb nc.hsb a)
        (NPair.word V W ix hV hW (.letter x))).symm μ h
  · exact (PObj.Corr.toPCorr (cU.tensor (cL x))).memMapsG_carried (PObj.Corr.toPCorr (cL x)) _ _
      (Grading.mapW_ell (Ψ := Ψ) (ltrNs gc.ltr nc.s nc.hs a) (ltrNsb gc.ltr nc.sb nc.hsb a)
        (NPair.word V W ix hV hW (.letter x))).symm μ h
  · obtain ⟨f₀, hf₀⟩ := hgens g hg
    have hW' := WrapData.Checks.mapW (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW)
      (ns := ltrNs gc.ltr nc.s nc.hs a) (nsb := ltrNsb gc.ltr nc.sb nc.hsb a) (gc.ltr a).hW
    refine (PObj.Corr.toPCorr (WrapData.wpCorr (gc.ltr a).hW hW' (rnest (leaves g.1)))).memMapsG_carried
      (PObj.Corr.toPCorr (WrapData.wpCorr (gc.ltr a).hW hW' (rnest (leaves g.2.1)))) _ _
      (f := (gc.ltr a).g.Fm ((toNest (gl R₀ D₀) g.1).inv ≫ f₀ ≫ (toNest (gl R₀ D₀) g.2.1).hom)) ?_ μ h
    rw [Grading.mapW_Fm, tm_word, mapA_comp, mapA_comp, mapA_toNest, mapA_toNest_inv, Grading.Fm_comp,
      Grading.Fm_comp, ← hf₀]
  · refine (PObj.Corr.toPCorr (PObj.Corr.ofWord (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (G := G₀)
        .empty)).memMapsG_carried
      (PObj.Corr.toPCorr cU) _ _ (f := (gc.ltr a).cupR ≫ (gc.ltr a).g.s ◁ (λ_ (gc.ltr a).g.sb).inv) ?_ μ h
    rw [tm_comp _ ((ltrNs gc.ltr nc.s nc.hs a).tensor (ltrNsb gc.ltr nc.sb nc.hsb a)), tm_whiskerLeft,
      tm_leftUnitor_inv]

/-- **The listed membership maps of the check of a carried rule are carried** (Section 44). -/
theorem nMapsG_carried (x : Rule gc.Φ.n) (hx : x.Legal gc.Φ) (c : ℕ) :
    ∀ μ ∈ nMapsG G R D z O (nc.mapC Ψ ix hV hW).ltr (nc.mapC Ψ ix hV hW).Rs x hx c, CarriedW Ψ ix hV hW μ.2.2 := by
  have cX := PObj.Corr.ofWord (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (G := G₀) (codeWord G R D z c)
  have cB := PObj.Corr.mapW Ψ ix hV hW (gc.Rs.B x hx) (nc.nB x hx)
  exact (PObj.Corr.toPCorr ((flatWCorr gc.ltr nc.s nc.sb nc.hs nc.hsb (x.lhs gc.Φ) cX).tensor cB)).memMapsG_carried
    (PObj.Corr.toPCorr (cB.tensor (flatWCorr gc.ltr nc.s nc.sb nc.hs nc.hsb x.rhs cX))) _ _
    ((nc.rdCorr Ψ ix hV hW x hx).N (NPair.word V W ix hV hW (codeWord G R D z c)))

/-- **The listed membership maps of an overlap of carried checks are carried** (Lemma 44.1). -/
theorem ovlMapsG_carried (dd : OvlDec gc.Φ) :
    ∀ μ ∈ ovlMapsG G R D z O (nc.mapC Ψ ix hV hW).Rs dd, CarriedW Ψ ix hV hW μ.2.2 := by
  refine (PObj.Corr.toPCorr (flatPathCorr nc (SPath.step dd.s₂ dd.J))).memMapsG_carried
    (PObj.Corr.toPCorr ((flatPathCorr nc (SPath.step dd.s₁ dd.H)).tensor
      (flatPvCorr gc.ltr nc.s nc.sb nc.hs nc.hsb dd.H.last))) _ _
    (f := (Spaces.Graded.strS gc.ltr dd.H.last).bend
      (d₀.adjoint ((SPath.step dd.s₂ dd.J).mapTo gc.Rs dd.hJ) ≫ (SPath.step dd.s₁ dd.H).mapTo gc.Rs rfl)) ?_
  have hb := (nc.strC Ψ ix hV hW dd.H.last).bend (nc.pathN Ψ ix hV hW (SPath.step dd.s₂ dd.J))
    (nc.pathN Ψ ix hV hW (SPath.step dd.s₁ dd.H))
    (d₀.adjoint ((SPath.step dd.s₂ dd.J).mapTo gc.Rs dd.hJ) ≫ (SPath.step dd.s₁ dd.H).mapTo gc.Rs rfl)
  rw [tm_comp _ (nc.strC Ψ ix hV hW dd.w).nV, tm_adjoint, ← nc.path_map_to Ψ ix hV hW (SPath.step dd.s₂ dd.J) dd.hJ,
    ← nc.path_map_to Ψ ix hV hW (w' := dd.H.last) (SPath.step dd.s₁ dd.H) rfl] at hb
  exact hb

/-- **The listed membership maps of the input letters at new objects are carried** (Section 44): at the carried
input letters the bent range projections are carried, at the zero objects they vanish. -/
theorem ansMapsG_carried (inp : GradedInputs G₀ gc) {Zc Ac : inp.ι → BalObj (extA G R D z O)}
    (nZ : ∀ y, NPair V W (inp.Z y) (Zc y)) (nA : ∀ y, NPair V W (inp.A y).X (Ac y)) {ι₀ : Type}
    (Z₀ : ι₀ → BalObj (extA G R D z O)) (h₀ : ∀ y, 𝟙 (Z₀ y) = 0) (Zs : inp.ι → BalObj (extA G R D z O))
    (uZ : ∀ y, Zs y ≅ Zc y) (huZ : ∀ y, (BalObj.monoidalDagger (extA G R D z O)).adjoint (uZ y).hom = (uZ y).inv)
    (i : (reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).ι) :
    ∀ μ ∈ ansMapsG G R D z O (nc.mapC Ψ ix hV hW).ltr ((reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).A i)
      ((reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).v i)
      ((reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).e i), CarriedW Ψ ix hV hW μ.2.2 := by
  rcases i with y | y
  · have cA := PObj.Corr.mapW Ψ ix hV hW (inp.A y) (nA y)
    refine (PObj.Corr.toPCorr cA).memMapsG_carried
      (PObj.Corr.toPCorr (cA.tensor (flatPvCorr gc.ltr nc.s nc.sb nc.hs nc.hsb (inp.v y)))) _ _
      (f := (Spaces.Graded.strS gc.ltr (inp.v y)).bend (d₀.adjoint (inp.e y) ≫ inp.e y)) ?_
    have hb := (nc.strC Ψ ix hV hW (inp.v y)).bend (nA y) (nA y) (d₀.adjoint (inp.e y) ≫ inp.e y)
    rw [tm_comp _ (nZ y), tm_adjoint] at hb
    have key : (BalObj.monoidalDagger (extA G R D z O)).adjoint ((uZ y).hom ≫ carriedE Ψ ix hV hW nc inp nZ nA y) ≫
        (uZ y).hom ≫ carriedE Ψ ix hV hW nc inp nZ nA y =
          (BalObj.monoidalDagger (extA G R D z O)).adjoint (carriedE Ψ ix hV hW nc inp nZ nA y) ≫
            carriedE Ψ ix hV hW nc inp nZ nA y := by
      rw [(BalObj.monoidalDagger (extA G R D z O)).adjoint_comp, huZ y, Category.assoc, Iso.inv_hom_id_assoc]
    exact (congrArg (Spaces.Graded.strS (nc.mapC Ψ ix hV hW).ltr (inp.v y)).bend key).trans hb
  · refine (PObj.Corr.toPCorr (PObj.Corr.ofWord (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (G := G₀)
        .empty)).memMapsG_carried
      (PObj.Corr.toPCorr ((PObj.Corr.ofWord (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (G := G₀) .empty).tensor
        (flatPvCorr gc.ltr nc.s nc.sb nc.hs nc.hsb []))) _ _ (f := 0) ?_
    rw [tm_zero, reNamedInputs_e_inr, Limits.comp_zero]
    simp [GStrand.bend]
    rfl

/-! ### Over an equal family of generators -/

section OfGens

variable {G₂ : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl (extR G R D z O) (extD G R D z O)) X ⟶
  real (gl (extR G R D z O) (extD G R D z O)) Y)} (h : mapGens Ψ ix hV hW G₀ = G₂)

include h in
/-- **The blocks of the presented wraps of the unit of the carried letters are carried**, over an equal family of
generators. -/
theorem unitBlocks_carried (a : GLetter gc.Φ.n) (s : (((nc.mapC Ψ ix hV hW).ofGens h).ltr a).W.unit.ι → ℝ) :
    ∀ μ ∈ blockMapsG G R D z O (P := (((nc.mapC Ψ ix hV hW).ofGens h).ltr a).W.unit.obj) s,
      CarriedW Ψ ix hV hW μ.2.2 :=
  (PCorr.mono (gens_subset_of_eq h) (PObj.Corr.toPCorr (PObj.Corr.mapW Ψ ix hV hW (gc.ltr a).W.unit.obj
    (NPair.wrap Ψ (ltrNs gc.ltr nc.s nc.hs a) (ltrNsb gc.ltr nc.sb nc.hsb a) (NPair.unit V W))))).blockMapsG_carried s

include h in
/-- **The blocks of the presented wraps of the letters by the carried letters are carried**, over an equal family of
generators. -/
theorem letterBlocks_carried (a : GLetter gc.Φ.n) (l : Bool ⊕ κ)
    (s : ((((nc.mapC Ψ ix hV hW).ofGens h).ltr a).W.letter l).ι → ℝ) :
    ∀ μ ∈ blockMapsG G R D z O (P := ((((nc.mapC Ψ ix hV hW).ofGens h).ltr a).W.letter l).obj) s,
      CarriedW Ψ ix hV hW μ.2.2 :=
  (PCorr.mono (gens_subset_of_eq h) (PObj.Corr.toPCorr (PObj.Corr.mapW Ψ ix hV hW ((gc.ltr a).W.letter l).obj
    (NPair.wrap Ψ (ltrNs gc.ltr nc.s nc.hs a) (ltrNsb gc.ltr nc.sb nc.hsb a)
      (NPair.word V W ix hV hW (.letter l)))))).blockMapsG_carried s

include h in
/-- **The blocks of the unit word are carried.** -/
theorem emptyBlocks_carried
    (s : (PObj.ofWord (genWordCat (BalObj.monoidalDagger (extA G R D z O)) G₂) .empty).ι → ℝ) :
    ∀ μ ∈ blockMapsG G R D z O (P := PObj.ofWord (genWordCat (BalObj.monoidalDagger (extA G R D z O)) G₂) .empty) s,
      CarriedW Ψ ix hV hW μ.2.2 :=
  (PCorr.mono (gens_subset_of_eq h) (PObj.Corr.toPCorr (PObj.Corr.ofWord (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW)
    (G := G₀) .empty))).blockMapsG_carried s

/-- **The blocks of the carried objects `B_r` are carried**, over an equal family of generators. -/
theorem ruleBlocks_carried (r : Rule gc.Φ.n) (hr : r.Legal gc.Φ) :
    ∀ s, ∀ μ ∈ blockMapsG G R D z O (P := ((nc.mapC Ψ ix hV hW).ofGens h).Rs.B r hr) s, CarriedW Ψ ix hV hW μ.2.2 :=
  blockMapsG_ofGens_B h (nc.mapC Ψ ix hV hW).Rs r hr fun s =>
    (PObj.Corr.toPCorr (PObj.Corr.mapW Ψ ix hV hW (gc.Rs.B r hr) (nc.nB r hr))).blockMapsG_carried s

/-- **The membership maps of the carried letters are carried**, over an equal family of generators. -/
theorem letMaps_ofGens_carried (hgens : ∀ g ∈ extGens G R D z O Gs, CarriedW Ψ ix hV hW g.2.2)
    (a : GLetter gc.Φ.n) :
    ∀ μ ∈ letMapsG G R D z O Gs (((nc.mapC Ψ ix hV hW).ofGens h).ltr a), CarriedW Ψ ix hV hW μ.2.2 := by
  intro μ hμ
  have hμ' : μ ∈ letMapsG G R D z O Gs ((nc.mapC Ψ ix hV hW).ltr a) := by
    rw [← letMapsG_ofGens h]; exact hμ
  exact letMapsG_carried nc hgens a μ hμ'

/-- **The membership maps of the checks of the carried rules are carried**, over an equal family of
generators. -/
theorem nMaps_ofGens_carried (x : Rule gc.Φ.n) (hx : x.Legal gc.Φ) (c : ℕ) :
    ∀ μ ∈ nMapsG G R D z O ((nc.mapC Ψ ix hV hW).ofGens h).ltr ((nc.mapC Ψ ix hV hW).ofGens h).Rs x hx c,
      CarriedW Ψ ix hV hW μ.2.2 := by
  intro μ hμ
  have hμ' : μ ∈ nMapsG G R D z O (nc.mapC Ψ ix hV hW).ltr (nc.mapC Ψ ix hV hW).Rs x hx c := by
    rw [← nMapsG_ofGens h]; exact hμ
  exact nMapsG_carried nc x hx c μ hμ'

/-- **The membership maps of the overlaps of the carried checks are carried**, over an equal family of
generators. -/
theorem ovlMaps_ofGens_carried (dd : OvlDec gc.Φ) :
    ∀ μ ∈ ovlMapsG G R D z O ((nc.mapC Ψ ix hV hW).ofGens h).Rs dd, CarriedW Ψ ix hV hW μ.2.2 := by
  intro μ hμ
  have hμ' : μ ∈ ovlMapsG G R D z O (nc.mapC Ψ ix hV hW).Rs dd := by
    rw [← ovlMapsG_ofGens h]; exact hμ
  exact ovlMapsG_carried nc dd μ hμ'

variable (inp : GradedInputs G₀ gc) {Zc Ac : inp.ι → BalObj (extA G R D z O)}
  (nZ : ∀ y, NPair V W (inp.Z y) (Zc y)) (nA : ∀ y, NPair V W (inp.A y).X (Ac y)) {ι₀ : Type}
  (Z₀ : ι₀ → BalObj (extA G R D z O)) (h₀ : ∀ y, 𝟙 (Z₀ y) = 0) (Zs : inp.ι → BalObj (extA G R D z O))
  (uZ : ∀ y, Zs y ≅ Zc y) (huZ : ∀ y, (BalObj.monoidalDagger (extA G R D z O)).adjoint (uZ y).hom = (uZ y).inv)

/-- **The blocks of the presented objects of the input letters at new objects are carried**, over an equal family of
generators. -/
theorem ansBlocks_carried (i : (reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).ι)
    (s : (((reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).ofGens h).A i).ι → ℝ) :
    ∀ μ ∈ blockMapsG G R D z O (P := ((reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).ofGens h).A i) s,
      CarriedW Ψ ix hV hW μ.2.2 := by
  rcases i with y | y
  · exact (PCorr.mono (gens_subset_of_eq h)
      (PObj.Corr.toPCorr (PObj.Corr.mapW Ψ ix hV hW (inp.A y) (nA y)))).blockMapsG_carried s
  · exact (PCorr.mono (gens_subset_of_eq h) (PObj.Corr.toPCorr (PObj.Corr.ofWord (Ψ := Ψ) (ix := ix) (hV := hV)
      (hW := hW) (G := G₀) .empty))).blockMapsG_carried s

/-- **The membership maps of the input letters at new objects are carried**, over an equal family of generators. -/
theorem ansMaps_ofGens_carried (i : (reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).ι) :
    ∀ μ ∈ ansMapsG G R D z O ((nc.mapC Ψ ix hV hW).ofGens h).ltr
      (((reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).ofGens h).A i)
      (((reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).ofGens h).v i)
      (((reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).ofGens h).e i), CarriedW Ψ ix hV hW μ.2.2 := by
  intro μ hμ
  rw [ansMapsG_ofGens h] at hμ
  exact ansMapsG_carried nc inp nZ nA Z₀ h₀ Zs uZ huZ i μ hμ

end OfGens

end Carried

end SymPlGH.Decision.Compile.Bal.OddCol
