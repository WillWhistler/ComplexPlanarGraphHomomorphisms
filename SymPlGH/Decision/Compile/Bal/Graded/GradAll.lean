module

public import SymPlGH.Decision.Compile.Bal.Graded.GradReadsIn

/-!
# Every listed form reads a summand

Section 43 (a range is given by an isometry `j` into a sum of words), Section 44, completeness
direction. The listed forms of the presentations of a grading part (the presenting forms of an entry, the products of
two lists, the presented wraps of right-nested words, the right-nested wraps along a string, the presentations of `V V̄`
and the objects of the reductions) are exactly the summands of the presented objects: when every presenting form of the
entries reads a summand of the given presentation with a scalar, every form of these lists reads a summand of the
composite presentation with the product of the scalars of its leaves (`AllRd`; `wpS`, `fwS`, `pathS` the scalars).

The memberships of a grading part are read in every pair of listed forms (`memsOf`): each reads the block of a map
between two summands, with the product of their scalars (`rd_memsOf`, `memMap`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

namespace GradAll

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC PObj GradRd

universe u v

-- The arrows of a category are read through `Category.toCategoryStruct`, as in the files of the forms.
attribute [-instance] CategoryTheory.catToReflQuiver

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-! ### Every form of a list reads a summand -/

section Def

variable (r : FlatCat d) (mat : ℕ → FM) (rows cols : ℕ → ℕ)

/-- **Every form of the list reads a summand with its scalar**: every form reads `c_q j_q` for a summand `q`. -/
def AllRd (L : List TM) {τ : Type} {Lf : τ → C} {T : WordCat Lf d} (P : PObj T) (c : P.ι → ℝ) : Prop :=
  ∀ t ∈ L, ∃ q, Reads r mat rows cols t (((c q : ℝ) : ℂ) • P.j q)

end Def

section Pairs

variable {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ}

/-- **The products of two lists read the summands of the tensor product**, with the products of the scalars. -/
theorem AllRd.pairs (hV : ModelTab r mat rows cols V N) {τ : Type} {Lf : τ → C} {T : WordCat Lf d}
    {A B : PObj T} {LA LB : List TM} {cA : A.ι → ℝ} {cB : B.ι → ℝ} (hA : AllRd r mat rows cols LA A cA)
    (hB : AllRd r mat rows cols LB B cB) (gA : ∀ q, GoodOb r N (real Lf (A.P q)))
    (gB : ∀ q, GoodOb r N (real Lf (B.P q))) :
    AllRd r mat rows cols (pairsT V LA LB) (A.tensor B) (fun p => cA p.1 * cB p.2) := by
  intro t ht
  simp only [pairsT, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨a, ha, b, hb, rfl⟩ := ht
  obtain ⟨qa, ra⟩ := hA a ha
  obtain ⟨qb, rb⟩ := hB b hb
  refine ⟨(qa, qb), ?_⟩
  have h := Reads.congr (Reads.ttens hV ra rb (gA qa) (gB qb)) (smul_tensorHom_smul _ _ _ _)
  exact Reads.congr h (by rw [Complex.ofReal_mul])

/-- The single identity form of the unit reads the summand of the presentation of the empty word. -/
theorem AllRd.unit (hV : ModelTab r mat rows cols V N) :
    AllRd r mat rows cols [V.tid [0]] (ofWord (genWordCat d G) .empty) fun _ => 1 := by
  intro t ht
  rw [List.mem_singleton] at ht
  subst ht
  refine ⟨(), ?_⟩
  have h := Reads.tid' hV (GoodOb.unit (N := N) hV.unit) (ol_unit_zero hV)
  simpa using h

end Pairs

/-! ### The presented wraps of right-nested words -/

section Wrap

variable {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ} {lc : Λ ⊕ κ → ℕ}

/-- **The scalars of the presented wrap of a right-nested word**: the products of the square roots of the weights of
the summands of its leaves. -/
def wpS {gr : Grading d} (W : WrapData (genWordCat d G) gr) (hW : W.Checks) :
    (l : List (Option (Λ ⊕ κ))) → (W.wp hW (rnest l)).1.ι → ℝ
  | [], _ => 1
  | [o], q => Real.sqrt ((W.wp hW (leafO o)).1.w q)
  | o :: o' :: l, q =>
    Real.sqrt ((W.wp hW (leafO o)).1.w (q : (W.wp hW (leafO o)).1.ι × (W.wp hW (rnest (o' :: l))).1.ι).1) *
      wpS W hW (o' :: l) (q : (W.wp hW (leafO o)).1.ι × (W.wp hW (rnest (o' :: l))).1.ι).2

/-- **Every presenting form of the wrap of a right-nested word reads a summand** of its presented wrap, with the
product of the scalars of its leaves, when the presenting forms of the wraps of the unit and of the letters read their
summands with the square roots of their weights. -/
theorem allRd_wpj (hV : ModelTab r mat rows cols V N) (hw : WordRd r N R D lc) (ℓ : GLetC) (gr : Grading d)
    (hs : r.ol gr.s = [lS ℓ]) (hsb : r.ol gr.sb = [lSb ℓ]) (hcode : lS ℓ ≤ N ∧ lSb ℓ ≤ N)
    (hcup : Reads r mat rows cols (cupT ℓ) gr.cup) (Wl : List WrapC) (li : ℕ)
    (W : WrapData (genWordCat d G) gr) (hW : W.Checks)
    (hU : AllRd r mat rows cols (jW ℓ Wl li 0) W.unit.obj fun u => Real.sqrt (W.unit.w u))
    (hL : ∀ x, AllRd r mat rows cols (jW ℓ Wl li (lc x)) (W.letter x).obj fun u => Real.sqrt ((W.letter x).w u)) :
    ∀ l : List (Option (Λ ⊕ κ)), l ≠ [] →
      AllRd r mat rows cols (wpj V ℓ Wl li (l.map (optCode lc))) (W.wp hW (rnest l)).1.obj (wpS W hW l)
  | [], h => absurd rfl h
  | [none], _ => hU
  | [some x], _ => hL x
  | o :: o' :: l, _ => by
    intro t ht
    rw [List.map_cons, wpj_cons _ _ _ _ _ (by simp)] at ht
    obtain ⟨t₁, ht₁, ht'⟩ := List.mem_flatMap.1 ht
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 ht'
    have leaf : ∀ o : Option (Λ ⊕ κ), AllRd r mat rows cols (jW ℓ Wl li (optCode lc o)) (W.wp hW (leafO o)).1.obj
        fun u => Real.sqrt ((W.wp hW (leafO o)).1.w u) := by
      intro o
      cases o with
      | none => exact hU
      | some z => exact hL z
    obtain ⟨q₁, r₁⟩ := leaf o t₁ ht₁
    obtain ⟨q₂, r₂⟩ := allRd_wpj hV hw ℓ gr hs hsb hcode hcup Wl li W hW hU hL (o' :: l) (by simp) t₂ ht₂
    refine ⟨(q₁, q₂), ?_⟩
    have hu := hV.unit
    have hm := rd_muT hV ℓ gr hs hsb hcode hcup (hw.good_real hu (leafO o)) (hw.good_real hu (rnest (o' :: l)))
    rw [hw.ol_leaf hu o, hw.ol_rnest hu (l := o' :: l) (by simp)] at hm
    have hk := Reads.congr (Reads.ttens hV r₁ r₂ (hw.good_real hu _) (hw.good_real hu _))
      (smul_tensorHom_smul _ _ _ _)
    have hk2 := Reads.congr (Reads.tcomp (Reads.tadj hm) hk) (Linear.comp_smul _ _ _ _ _ _)
    exact Reads.congr hk2 (by simp only [wpS, Complex.ofReal_mul]; rfl)

end Wrap

/-! ### A family of grading letters -/

/-- **The presenting forms of the wraps of the unit and of the letters read their summands** with the square roots of
their weights (Section 44). -/
structure LetAll (r : FlatCat d) (mat : ℕ → FM) (rows cols : ℕ → ℕ) (lc : Λ ⊕ κ → ℕ) (lets : List GLetC)
    (Wl : List WrapC) {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G) : Prop where
  unit : ∀ a, AllRd r mat rows cols (jW (letOf lets (cl Φ a)) Wl (letIdx lets (cl Φ a)) 0) (ltr a).W.unit.obj
    fun u => Real.sqrt ((ltr a).W.unit.w u)
  letter : ∀ a x, AllRd r mat rows cols (jW (letOf lets (cl Φ a)) Wl (letIdx lets (cl Φ a)) (lc x))
    ((ltr a).W.letter x).obj fun u => Real.sqrt (((ltr a).W.letter x).w u)

/-- **The scalars of the right-nested wrap of a presented object along a string**: those of the object, then of the
presented wraps of the words of its summands. -/
def fwS {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G) (Z : PObj (genWordCat d G)) (zS : Z.ι → ℝ) :
    (u : List (GLetter Φ.n)) → (flatW ltr u Z).ι → ℝ
  | [], q => zS q
  | a :: u, q => fwS ltr Z zS u q.1 * wpS (ltr a).W (ltr a).hW (leaves ((flatW ltr u Z).P q.1)) q.2

/-- The scalars of the presentation of `V V̄` of a strand. -/
abbrev pvS {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G) (x : List (GLetter Φ.n)) : (flatPv ltr x).ι → ℝ :=
  fwS ltr (ofWord (genWordCat d G) .empty) (fun _ => 1) x

namespace LetAll

variable {S : Submonoid ℝ} {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ}
  {lc : Λ ⊕ κ → ℕ} {lets : List GLetC} {Wl : List WrapC} {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G}
  (H : LetRd S r mat rows cols V N lc lets Wl ltr) (HA : LetAll r mat rows cols lc lets Wl ltr)
include H HA

/-- The presented wrap of a right-nested word by the letter `a`. -/
theorem allRd_wpj (a : GLetter Φ.n) (l : List (Option (Λ ⊕ κ))) (hl : l ≠ []) :
    AllRd r mat rows cols (wpj V (letOf lets (cl Φ a)) Wl (letIdx lets (cl Φ a)) (l.map (optCode lc)))
      ((ltr a).W.wp (ltr a).hW (rnest l)).1.obj (wpS (ltr a).W (ltr a).hW l) :=
  GradAll.allRd_wpj H.tab H.word (letOf lets (cl Φ a)) (ltr a).g (H.s a) (H.sb a) (H.code a) (H.cup a) Wl
    (letIdx lets (cl Φ a)) (ltr a).W (ltr a).hW (HA.unit a) (HA.letter a) l hl

/-- **Every wrap form reads a summand of the right-nested wrap** of a presented object along a string. -/
theorem allRd_wrS (Z : PObj (genWordCat d G)) (hZ : GoodOb r N Z.X) {LZ : List TM} {zS : Z.ι → ℝ}
    (htZ : AllRd r mat rows cols LZ Z zS) : ∀ u : List (GLetter Φ.n),
    AllRd r mat rows cols (wrS V lets Wl (u.map (cl Φ)) LZ) (flatW ltr u Z).obj (fwS ltr Z zS u)
  | [] => by
    intro t ht
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 ht
    obtain ⟨q, hr⟩ := htZ A hA
    refine ⟨q, ?_⟩
    have hu := GoodOb.unit (N := N) H.tab.unit
    have h1 := Reads.tlam' H.tab (hZ.tensor hu) (l := A.1 ++ [0])
      (by rw [r.ol_tensor, hr.1, ol_unit_zero H.tab])
    have h2 := Reads.trho' H.tab hZ hr.1.symm
    exact Reads.congr (Reads.tcomp (Reads.tcomp h1 h2) hr) (Linear.comp_smul _ _ _ _ _ _)
  | a :: u => by
    intro t ht
    simp only [List.map_cons, wrS, List.foldr_cons, wrStep, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨B, hB, C', hC, rfl⟩ := ht
    obtain ⟨q₁, ihj⟩ := allRd_wrS Z hZ htZ u B hB
    obtain ⟨h1, h2, g1, g2, -, -⟩ := H.rd_strand u
    have hs := H.s a
    have hsb := H.sb a
    have gs := H.good_s a
    have gsb := H.good_sb a
    have hE := Reads.triv' H.tab ((gs.tensor g1).tensor (hZ.tensor (g2.tensor gsb)))
      (l := [lS (letOf lets (cl Φ a))] ++ B.1 ++ [lSb (letOf lets (cl Φ a))])
      (by rw [ihj.1]; simp only [r.ol_tensor, hs, hsb, List.append_assoc])
      (GradRd.triv_eP r (GStrand.letter (ltr a)) (Spaces.Graded.strS ltr u) Z.X)
    have hjn := Reads.congr (Reads.comp_triv ihj (GradRd.triv_toNest r (gl R D) ((flatW ltr u Z).P q₁)))
      (Linear.smul_comp _ _ _ _ _ _)
    have hF := Reads.congr (rd_fmT H.tab (letOf lets (cl Φ a)) (ltr a).g hs hsb (H.code a) hjn
      (H.word.good_real H.tab.unit _)) (Grading.Fm_smul _ _ _)
    have hw2 : B.2.1 = (leaves ((flatW ltr u Z).P q₁)).map (optCode lc) := by
      rw [ihj.2.1, H.word.ol_real H.tab.unit, wcode_leaves]
    rw [hw2] at hC
    obtain ⟨q₂, hCr⟩ := LetAll.allRd_wpj H HA a (leaves ((flatW ltr u Z).P q₁)) (leaves_ne _) C' hC
    refine ⟨⟨q₁, q₂⟩, ?_⟩
    have hk := Reads.congr (Reads.tcomp hF hCr) (smul_comp_smul _ _ _ _)
    have hk2 := Reads.congr (Reads.tcomp hE hk) (Linear.comp_smul _ _ _ _ _ _)
    exact Reads.congr hk2 (by simp only [fwS, Complex.ofReal_mul]; rfl)

/-- **Every form of the presentation of `V V̄` of a strand reads a summand.** -/
theorem allRd_pvT (x : List (GLetter Φ.n)) :
    AllRd r mat rows cols (pvT V lets Wl (x.map (cl Φ))) (flatPv ltr x).obj (pvS ltr x) := by
  obtain ⟨h1, h2, g1, g2, -, -⟩ := H.rd_strand x
  have hu := GoodOb.unit (N := N) H.tab.unit
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  obtain ⟨q, hw⟩ := LetAll.allRd_wrS H HA (ofWord _ .empty) hu (AllRd.unit H.tab) x t' ht'
  exact ⟨q, Reads.congr (Reads.tcomp (Reads.twl' H.tab g1 h1 (Reads.tlam_i' H.tab g2 h2) (hu.tensor g2)) hw)
    (Linear.comp_smul _ _ _ _ _ _)⟩

end LetAll

/-! ### The objects of the reductions -/

/-- **The presenting forms of the rule entries read the summands of the objects `B_r`** with the square roots of
their weights (Section 44). -/
def RuleAll (r : FlatCat d) (mat : ℕ → FM) (rows cols : ℕ → ℕ) (rules : List RulC) {Φ : Factors}
    {ltr : GLetter Φ.n → GLetS (d := d) G} (Rs : GRules ltr) : Prop :=
  ∀ x h, AllRd r mat rows cols (presJ (ruleOf rules (cr Φ x)).2.1) (Rs.B x h) fun u => Real.sqrt ((Rs.B x h).w u)

/-- **The scalars of the flat presentation of the object of a reduction.** -/
def pathS {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G} (Rs : GRules ltr) :
    {w : List (GLetter Φ.n)} → (P : SPath Φ w) → (flatPath Rs P).ι → ℝ
  | _, .done _, _ => 1
  | _, .step sd rest, q =>
    fwS ltr (Rs.B sd.r sd.h) (fun u => Real.sqrt ((Rs.B sd.r sd.h).w u)) sd.p q.1 * pathS Rs rest q.2

namespace RuleAll

variable {S : Submonoid ℝ} {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ}
  {lc : Λ ⊕ κ → ℕ} {lets : List GLetC} {Wl : List WrapC} {fac : List ℕ} {rules : List RulC} {Φ : Factors}
  {ltr : GLetter Φ.n → GLetS (d := d) G} {Rs : GRules ltr}
  (H : LetRd S r mat rows cols V N lc lets Wl ltr) (HA : LetAll r mat rows cols lc lets Wl ltr)
  (HR : RuleRd S r mat rows cols V N lets fac rules Rs) (HB : RuleAll r mat rows cols rules Rs)
include H HA HR HB

/-- **Every form of the object of a reduction reads a summand of its flat presentation.** -/
theorem allRd_path : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w),
    AllRd r mat rows cols (pathT V lets Wl rules fac (codesOf P) (w.map (cl Φ))).2.1 (flatPath Rs P).obj
      (pathS Rs P)
  | _, .done w => AllRd.unit H.tab
  | w, .step sd rest => by
    have ih := allRd_path rest
    have e1 : codesOf (SPath.step sd rest) = (sd.p.length, cr Φ sd.r) :: codesOf rest := rfl
    rw [e1, pathT_cons, StepD.applyAt_eq fac HR.fac_eq sd]
    unfold pathStep
    simp only []
    rw [take_codes_step sd]
    have hW := LetAll.allRd_wrS H HA (Rs.B sd.r sd.h) (HR.B_good sd.r sd.h) (HB sd.r sd.h) sd.p
    exact AllRd.pairs H.tab hW ih (fun _ => H.word.good_real H.tab.unit _) (fun _ => H.word.good_real H.tab.unit _)

end RuleAll

/-! ### The memberships read in pairs of listed forms -/

section Mems

variable {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- **The block of a map between two summands**, with the scalars of the summands. -/
def memMap {τ : Type} {Lf : τ → C} {T : WordCat Lf d} {A B : PObj T} (cA : A.ι → ℝ) (cB : B.ι → ℝ) (φ : A.X ⟶ B.X)
    (qa : A.ι) (qb : B.ι) : real Lf (A.P qa) ⟶ real Lf (B.P qb) :=
  d.adjoint (((cA qa : ℝ) : ℂ) • A.j qa) ≫ φ ≫ (((cB qb : ℝ) : ℂ) • B.j qb)

/-- **Every membership of a map read in two lists of forms reads a block of the map** between two summands. -/
theorem rd_memsOf {τ : Type} {Lf : τ → C} {T : WordCat Lf d} {A B : PObj T} {LA LB : List TM} {cA : A.ι → ℝ}
    {cB : B.ι → ℝ} (hA : AllRd r mat rows cols LA A cA) (hB : AllRd r mat rows cols LB B cB) {f : TM}
    {φ : A.X ⟶ B.X} (hf : Reads r mat rows cols f φ) :
    ∀ m ∈ memsOf LA LB f, ∃ qa qb, Reads r mat rows cols m (memMap cA cB φ qa qb) := by
  intro m hm
  simp only [memsOf, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨a, ha, b, hb, rfl⟩ := hm
  obtain ⟨qa, ra⟩ := hA a ha
  obtain ⟨qb, rb⟩ := hB b hb
  exact ⟨qa, qb, Reads.congr (Reads.tcomp (Reads.tcomp (Reads.tadj ra) hf) rb) (Category.assoc _ _ _)⟩

/-- **The block of the range projection of a presented object** between two summands, with their scalars. -/
def blockMap {τ : Type} {Lf : τ → C} {T : WordCat Lf d} {P : PObj T} (c : P.ι → ℝ) (qa qb : P.ι) :
    real Lf (P.P qa) ⟶ real Lf (P.P qb) :=
  d.adjoint (((c qa : ℝ) : ℂ) • P.j qa) ≫ (((c qb : ℝ) : ℂ) • P.j qb)

/-- **Every membership of a block of the range projection reads a block** between two summands. -/
theorem rd_blockMems {τ : Type} {Lf : τ → C} {T : WordCat Lf d} {P : PObj T} {L : List TM} {c : P.ι → ℝ}
    (hP : AllRd r mat rows cols L P c) : ∀ m ∈ blockMems L, ∃ qa qb, Reads r mat rows cols m (blockMap c qa qb) := by
  intro m hm
  simp only [blockMems, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨a, ha, b, hb, rfl⟩ := hm
  obtain ⟨qa, ra⟩ := hP a ha
  obtain ⟨qb, rb⟩ := hP b hb
  exact ⟨qa, qb, Reads.tcomp (Reads.tadj ra) rb⟩

end Mems

end GradAll

end SymPlGH.Decision.Compile.Bal.Graded
