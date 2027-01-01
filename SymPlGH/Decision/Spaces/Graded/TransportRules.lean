module

public import SymPlGH.Decision.Spaces.Graded.TransportStrand

/-!
# Rules carried along a word functor

Section 44, the relations and the moving of plain wires past grade wires. Isomorphisms of
corresponding strands correspond when their maps are
carried (`SIso.Corr`); the isomorphisms built from the coherence maps do, in particular the splittings of the strands
of concatenated strings (`SIso.Corr.splitS`). The slides along corresponding strands are carried
(`GStrand.Corr.slide`). A rule of the target corresponds to a rule of the source (`RuleD.Corr`) when its strands and
its presented object correspond and its isometry is carried. Then the mate, the map `N_r` of the check and the
step are carried (`RuleD.Corr.mate`, `RuleD.Corr.N`, `RuleD.Corr.stepS`), and the check at corresponding
presented objects is carried (`RuleD.Corr.nmem`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile.Bal SymPlGH.Tensor.Symmetry PObj

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {R' : κ → C'} {D' : Λ → C'}
  {Ψ : WordFunctor d d' V W} {ix : Λ ⊕ κ → Nm} {hV : ∀ x, V (ix x) = gl R D x}
  {hW : ∀ x, W (ix x) = gl R' D' x} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-! ### Isomorphisms of strands -/

section SIso

variable {S₁ S₂ S₃ : GStrand (genWordCat d G)} {S₁' S₂' S₃' : GStrand (genWordCat d' (mapGens Ψ ix hV hW G))}

/-- **Corresponding isomorphisms of corresponding strands**: their maps are carried. -/
structure SIso.Corr (c₁ : GStrand.Corr Ψ ix hV hW G S₁' S₁) (c₂ : GStrand.Corr Ψ ix hV hW G S₂' S₂)
    (σ' : SIso S₁' S₂') (σ : SIso S₁ S₂) : Prop where
  e : σ'.e.hom = tm Ψ c₁.nV c₂.nV σ.e.hom
  eb : σ'.eb.hom = tm Ψ c₁.nVb c₂.nVb σ.eb.hom

/-- Corresponding strand isomorphisms have corresponding inverses. -/
theorem SIso.Corr.e_inv {c₁ : GStrand.Corr Ψ ix hV hW G S₁' S₁} {c₂ : GStrand.Corr Ψ ix hV hW G S₂' S₂}
    {σ' : SIso S₁' S₂'} {σ : SIso S₁ S₂} (h : SIso.Corr c₁ c₂ σ' σ) : σ'.e.inv = tm Ψ c₂.nV c₁.nV σ.e.inv := by
  rw [← σ'.e_adj, ← σ.e_adj, tm_adjoint, h.e]

/-- Correspondence of strand isomorphisms is compatible with composition. -/
theorem SIso.Corr.trans {c₁ : GStrand.Corr Ψ ix hV hW G S₁' S₁} {c₂ : GStrand.Corr Ψ ix hV hW G S₂' S₂}
    {c₃ : GStrand.Corr Ψ ix hV hW G S₃' S₃} {σ' : SIso S₁' S₂'} {σ : SIso S₁ S₂} {τ' : SIso S₂' S₃'}
    {τ : SIso S₂ S₃} (h : SIso.Corr c₁ c₂ σ' σ) (h' : SIso.Corr c₂ c₃ τ' τ) :
    SIso.Corr c₁ c₃ (σ'.trans τ') (σ.trans τ) where
  e := by
    show σ'.e.hom ≫ τ'.e.hom = tm Ψ c₁.nV c₃.nV (σ.e.hom ≫ τ.e.hom)
    rw [h.e, h'.e, tm_comp _ c₂.nV]
  eb := by
    show σ'.eb.hom ≫ τ'.eb.hom = tm Ψ c₁.nVb c₃.nVb (σ.eb.hom ≫ τ.eb.hom)
    rw [h.eb, h'.eb, tm_comp _ c₂.nVb]

/-- The left unit isomorphisms of corresponding strands correspond. -/
theorem SIso.Corr.unitL (c : GStrand.Corr Ψ ix hV hW G S₁' S₁) :
    SIso.Corr c (GStrand.Corr.unit.prod c) (SIso.unitL S₁') (SIso.unitL S₁) where
  e := (tm_leftUnitor_inv c.nV).symm
  eb := (tm_rightUnitor_inv c.nVb).symm

/-- Corresponding strand isomorphisms stay corresponding after a product on the left. -/
theorem SIso.Corr.prodLeft {P : GStrand (genWordCat d G)} {P' : GStrand (genWordCat d' (mapGens Ψ ix hV hW G))}
    (cP : GStrand.Corr Ψ ix hV hW G P' P) {c₁ : GStrand.Corr Ψ ix hV hW G S₁' S₁}
    {c₂ : GStrand.Corr Ψ ix hV hW G S₂' S₂} {σ' : SIso S₁' S₂'} {σ : SIso S₁ S₂} (h : SIso.Corr c₁ c₂ σ' σ) :
    SIso.Corr (cP.prod c₁) (cP.prod c₂) (SIso.prodLeft P' σ') (SIso.prodLeft P σ) where
  e := by
    show P'.V ◁ σ'.e.hom = tm Ψ (cP.nV.tensor c₁.nV) (cP.nV.tensor c₂.nV) (P.V ◁ σ.e.hom)
    rw [h.e, tm_whiskerLeft]
  eb := by
    show σ'.eb.hom ▷ P'.Vb = tm Ψ (c₁.nVb.tensor cP.nVb) (c₂.nVb.tensor cP.nVb) (σ.eb.hom ▷ P.Vb)
    rw [h.eb, tm_whiskerRight]

/-- The associativity isomorphisms of corresponding strands correspond. -/
theorem SIso.Corr.assoc (c₁ : GStrand.Corr Ψ ix hV hW G S₁' S₁) (c₂ : GStrand.Corr Ψ ix hV hW G S₂' S₂)
    (c₃ : GStrand.Corr Ψ ix hV hW G S₃' S₃) :
    SIso.Corr (c₁.prod (c₂.prod c₃)) ((c₁.prod c₂).prod c₃) (SIso.assoc S₁' S₂' S₃') (SIso.assoc S₁ S₂ S₃) where
  e := (tm_associator_inv c₁.nV c₂.nV c₃.nV).symm
  eb := (tm_associator c₃.nVb c₂.nVb c₁.nVb).symm

/-- **The splittings of the strands of concatenated strings correspond.** -/
theorem SIso.Corr.splitS {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G) (sN sbN : GLetter Φ.n → Nm)
    (hs : ∀ a, (ltr a).g.s = V (sN a)) (hsb : ∀ a, (ltr a).g.sb = V (sbN a)) :
    ∀ x y : List (GLetter Φ.n),
      SIso.Corr (GStrand.Corr.strS (Ψ := Ψ) ltr sN sbN hs hsb (x ++ y))
        ((GStrand.Corr.strS (Ψ := Ψ) ltr sN sbN hs hsb x).prod (GStrand.Corr.strS (Ψ := Ψ) ltr sN sbN hs hsb y))
        (Graded.splitS (ltrW Ψ ix hV hW ltr sN sbN hs hsb) x y) (Graded.splitS ltr x y)
  | [], y => SIso.Corr.unitL (GStrand.Corr.strS ltr sN sbN hs hsb y)
  | _ :: x, y => (SIso.Corr.prodLeft _ (SIso.Corr.splitS ltr sN sbN hs hsb x y)).trans
      (SIso.Corr.assoc _ (GStrand.Corr.strS ltr sN sbN hs hsb x) (GStrand.Corr.strS ltr sN sbN hs hsb y))

end SIso

/-! ### Slides -/

/-- **The slide along corresponding strands is carried.** -/
theorem GStrand.Corr.slide {S : GStrand (genWordCat d G)} {S' : GStrand (genWordCat d' (mapGens Ψ ix hV hW G))}
    (cS : GStrand.Corr Ψ ix hV hW G S' S) {A : C} {A' : C'} (an : NPair V W A A') :
    S'.slide A' = tm Ψ (cS.nV.tensor an) ((cS.nV.tensor (an.tensor cS.nVb)).tensor cS.nV) (S.slide A) := by
  unfold GStrand.slide
  rw [tm_comp _ ((cS.nV.tensor an).tensor (NPair.unit V W)),
    tm_comp _ ((cS.nV.tensor an).tensor (cS.nVb.tensor cS.nV)),
    tm_comp _ (cS.nV.tensor (an.tensor (cS.nVb.tensor cS.nV))),
    tm_comp _ (cS.nV.tensor ((an.tensor cS.nVb).tensor cS.nV)), tm_rightUnitor_inv (cS.nV.tensor an),
    tm_whiskerLeft (cS.nV.tensor an) (NPair.unit V W) (cS.nVb.tensor cS.nV), tm_adjoint, ← cS.ev,
    tm_associator cS.nV an (cS.nVb.tensor cS.nV),
    tm_whiskerLeft cS.nV (an.tensor (cS.nVb.tensor cS.nV)) ((an.tensor cS.nVb).tensor cS.nV),
    tm_associator_inv an cS.nVb cS.nV, tm_associator_inv cS.nV (an.tensor cS.nVb) cS.nV]

/-! ### Rules -/

section Rule

variable (Ψ ix hV hW G) in
/-- **A rule of the target corresponding to a rule of the source**: corresponding strands, a corresponding presented
object and the carried isometry. -/
structure RuleD.Corr (r' : RuleD (genWordCat d' (mapGens Ψ ix hV hW G))) (r : RuleD (genWordCat d G)) where
  cU : GStrand.Corr Ψ ix hV hW G r'.U r.U
  cU' : GStrand.Corr Ψ ix hV hW G r'.U' r.U'
  nB : NPair V W r.B.X r'.B.X
  cB : r'.B.Corr Ψ ix hV hW r.B nB
  R : r'.R = tm Ψ cU.nV (nB.tensor cU'.nV) r.R
  κ : r'.κ = r.κ

namespace RuleD.Corr

variable {r : RuleD (genWordCat d G)} {r' : RuleD (genWordCat d' (mapGens Ψ ix hV hW G))}

/-- **The mate is carried.** -/
theorem mate (c : RuleD.Corr Ψ ix hV hW G r' r) :
    r'.mate = tm Ψ (c.cU.nVb.tensor c.nB) c.cU'.nVb r.mate := by
  unfold RuleD.mate
  rw [tm_comp _ ((c.cU.nVb.tensor c.nB).tensor (NPair.unit V W)),
    tm_comp _ ((c.cU.nVb.tensor c.nB).tensor (c.cU'.nV.tensor c.cU'.nVb)),
    tm_comp _ (c.cU.nVb.tensor (c.nB.tensor (c.cU'.nV.tensor c.cU'.nVb))),
    tm_comp _ (c.cU.nVb.tensor (c.cU.nV.tensor c.cU'.nVb)),
    tm_comp _ ((c.cU.nVb.tensor c.cU.nV).tensor c.cU'.nVb),
    tm_comp _ ((NPair.unit V W).tensor c.cU'.nVb),
    tm_rightUnitor_inv (c.cU.nVb.tensor c.nB),
    tm_whiskerLeft (c.cU.nVb.tensor c.nB) (NPair.unit V W) (c.cU'.nV.tensor c.cU'.nVb), ← c.cU'.c,
    tm_associator c.cU.nVb c.nB (c.cU'.nV.tensor c.cU'.nVb),
    tm_whiskerLeft c.cU.nVb (c.nB.tensor (c.cU'.nV.tensor c.cU'.nVb)) (c.cU.nV.tensor c.cU'.nVb),
    tm_comp _ ((c.nB.tensor c.cU'.nV).tensor c.cU'.nVb), tm_associator_inv c.nB c.cU'.nV c.cU'.nVb,
    tm_whiskerRight (c.nB.tensor c.cU'.nV) c.cU.nV c.cU'.nVb, tm_adjoint, ← c.R,
    tm_associator_inv c.cU.nVb c.cU.nV c.cU'.nVb,
    tm_whiskerRight (c.cU.nVb.tensor c.cU.nV) (NPair.unit V W) c.cU'.nVb, ← c.cU.ev, tm_leftUnitor]

/-- **The map of the check is carried.** -/
theorem N (c : RuleD.Corr Ψ ix hV hW G r' r) {X : C} {X' : C'} (xn : NPair V W X X') :
    r'.N X' = tm Ψ ((c.cU.nV.tensor (xn.tensor c.cU.nVb)).tensor c.nB)
      (c.nB.tensor (c.cU'.nV.tensor (xn.tensor c.cU'.nVb))) (r.N X) := by
  unfold RuleD.N
  rw [tm_comp _ (((c.nB.tensor c.cU'.nV).tensor (xn.tensor c.cU.nVb)).tensor c.nB),
    tm_comp _ ((c.nB.tensor c.cU'.nV).tensor ((xn.tensor c.cU.nVb).tensor c.nB)),
    tm_comp _ (c.nB.tensor (c.cU'.nV.tensor ((xn.tensor c.cU.nVb).tensor c.nB))),
    tm_whiskerRight (c.cU.nV.tensor (xn.tensor c.cU.nVb)) ((c.nB.tensor c.cU'.nV).tensor (xn.tensor c.cU.nVb))
      c.nB,
    tm_whiskerRight c.cU.nV (c.nB.tensor c.cU'.nV) (xn.tensor c.cU.nVb), ← c.R,
    tm_associator (c.nB.tensor c.cU'.nV) (xn.tensor c.cU.nVb) c.nB,
    tm_associator c.nB c.cU'.nV ((xn.tensor c.cU.nVb).tensor c.nB),
    tm_whiskerLeft c.nB (c.cU'.nV.tensor ((xn.tensor c.cU.nVb).tensor c.nB))
      (c.cU'.nV.tensor (xn.tensor c.cU'.nVb)),
    tm_whiskerLeft c.cU'.nV ((xn.tensor c.cU.nVb).tensor c.nB) (xn.tensor c.cU'.nVb),
    tm_comp _ (xn.tensor (c.cU.nVb.tensor c.nB)), tm_associator xn c.cU.nVb c.nB,
    tm_whiskerLeft xn (c.cU.nVb.tensor c.nB) c.cU'.nVb, ← c.mate]

/-- **The check is carried** at corresponding presented objects. -/
theorem nmem (c : RuleD.Corr Ψ ix hV hW G r' r) {X : PObj (genWordCat d G)}
    {X' : PObj (genWordCat d' (mapGens Ψ ix hV hW G))} {xn : NPair V W X.X X'.X} (cX : X'.Corr Ψ ix hV hW X xn)
    (h : r.NMem X) : r'.NMem X' := by
  unfold RuleD.NMem at h ⊢
  rw [c.N xn]
  exact Mem.corr ((c.cU.F cX).tensor c.cB) (c.cB.tensor (c.cU'.F cX)) h

/-- **The step is carried** along corresponding strands. -/
theorem stepS (c : RuleD.Corr Ψ ix hV hW G r' r) {P Q : GStrand (genWordCat d G)}
    {P' Q' : GStrand (genWordCat d' (mapGens Ψ ix hV hW G))} (cP : GStrand.Corr Ψ ix hV hW G P' P)
    (cQ : GStrand.Corr Ψ ix hV hW G Q' Q) :
    r'.stepS P' Q' = tm Ψ (cP.nV.tensor (c.cU.nV.tensor cQ.nV))
      ((cP.nV.tensor (c.nB.tensor cP.nVb)).tensor (cP.nV.tensor (c.cU'.nV.tensor cQ.nV))) (r.stepS P Q) := by
  unfold RuleD.stepS
  rw [tm_comp _ (cP.nV.tensor ((c.nB.tensor c.cU'.nV).tensor cQ.nV)),
    tm_comp _ (cP.nV.tensor (c.nB.tensor (c.cU'.nV.tensor cQ.nV))),
    tm_comp _ ((cP.nV.tensor c.nB).tensor (c.cU'.nV.tensor cQ.nV)),
    tm_comp _ (((cP.nV.tensor (c.nB.tensor cP.nVb)).tensor cP.nV).tensor (c.cU'.nV.tensor cQ.nV)),
    tm_whiskerLeft cP.nV (c.cU.nV.tensor cQ.nV) ((c.nB.tensor c.cU'.nV).tensor cQ.nV),
    tm_whiskerRight c.cU.nV (c.nB.tensor c.cU'.nV) cQ.nV, ← c.R,
    tm_whiskerLeft cP.nV ((c.nB.tensor c.cU'.nV).tensor cQ.nV) (c.nB.tensor (c.cU'.nV.tensor cQ.nV)),
    tm_associator c.nB c.cU'.nV cQ.nV, tm_associator_inv cP.nV c.nB (c.cU'.nV.tensor cQ.nV),
    tm_whiskerRight (cP.nV.tensor c.nB) ((cP.nV.tensor (c.nB.tensor cP.nVb)).tensor cP.nV)
      (c.cU'.nV.tensor cQ.nV),
    ← cP.slide c.nB, tm_associator (cP.nV.tensor (c.nB.tensor cP.nVb)) cP.nV (c.cU'.nV.tensor cQ.nV)]

end RuleD.Corr

end Rule

end SymPlGH.Decision.Spaces.Graded
