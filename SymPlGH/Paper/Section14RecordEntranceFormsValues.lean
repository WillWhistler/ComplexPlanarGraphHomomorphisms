module

public import SymPlGH.Paper.Section14RecordEntranceForms
public import SymPlGH.Paper.Section14RecordEntranceFaces

/-!
# The values of the contents of `D₀` written with their forms (Lemma 14.21)

Every step of the record `entranceWithForms` appends nodes to the expressions and keeps the earlier values
(`Extends`); the node of the form it returns has the value of the operation of the step on the values of its parts.
So the content of every face written with its form has the value of the expression tree of the face
(`sectorStep_val`, `pairStep_val`, `faceStep_val`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-! ## Records extended by nodes -/

/-- **`r'` is `r` with nodes appended to its expressions.** -/
def Extends (r r' : Record) : Prop := ∃ es, r' = r.pushExprs es

theorem Extends.refl (r : Record) : Extends r r := ⟨[], rfl⟩

theorem Extends.trans {r₁ r₂ r₃ : Record} (h₁ : Extends r₁ r₂) (h₂ : Extends r₂ r₃) : Extends r₁ r₃ := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  exact ⟨a ++ b, (Record.pushExprs_append r₁ a b).symm⟩

theorem Extends.program {r r' : Record} (h : Extends r r') : r'.program = r.program := by
  obtain ⟨es, rfl⟩ := h
  exact Record.pushExprs_program r es

theorem Extends.length_le {r r' : Record} (h : Extends r r') : r.exprs.length ≤ r'.exprs.length := by
  obtain ⟨es, rfl⟩ := h
  rw [Record.pushExprs_length]; omega

theorem Extends.value (K : RecordKit) {r r' : Record} (h : Extends r r') {i : ℕ} (hi : i < r.exprs.length) :
    nodeValue K r' i = nodeValue K r i := by
  obtain ⟨es, rfl⟩ := h
  exact nodeValue_pushExprs_lt K r es hi

theorem Extends.faces {r r' : Record} (h : Extends r r') : r'.faces = r.faces ∧ r'.forms = r.forms ∧
    r'.graph = r.graph := by
  obtain ⟨es, rfl⟩ := h
  induction es generalizing r with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e es ih => exact ih (r := r.pushExpr e)

/-- **A step** from a record: the new record extends it, and the node of the returned form is a node of it. -/
def StepOK (r : Record) (rf : Record × BVForm) : Prop := Extends r rf.1 ∧ rf.2.node < rf.1.exprs.length

/-! ## The values of the steps -/

section Steps

variable (K : RecordKit) (banks : List ℕ) (base₀ : ℕ)

theorem push_last_value (r : Record) (a : List ENode) (e : ENode) :
    nodeValue K (r.pushExprs (a ++ [e])) (r.exprs.length + a.length) =
      e.value K r.program (nodeValue K (r.pushExprs a)) :=
  nodeValue_pushExprs_mid K r a e []

theorem boxStep_ok (R L : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) :
    StepOK r (boxStep banks base₀ R L tag t g r) ∧
      nodeValue K (boxStep banks base₀ R L tag t g r).1 (boxStep banks base₀ R L tag t g r).2.node =
        (ENode.fixed t [] g).value K r.program fun _ => NVal.unit := by
  refine ⟨⟨⟨_, rfl⟩, by simp [boxStep, Record.pushExprs_length]⟩, ?_⟩
  have := push_last_value K r [.fixedMap tag (bankNodes banks base₀ R L) g] (.fixed t [] g)
  simp only [List.singleton_append, List.length_singleton] at this
  exact this.trans rfl

theorem cupStep_ok (p : ℕ) (r : Record) :
    StepOK r (cupStep p r) ∧ nodeValue K (cupStep p r).1 (cupStep p r).2.node = NVal.cupOf (r.program.word p) := by
  refine ⟨⟨⟨_, rfl⟩, by simp [cupStep, Record.pushExprs_length]⟩, ?_⟩
  have := push_last_value K r [.cup p] (.cup p)
  simp only [List.singleton_append, List.length_singleton] at this
  exact this.trans rfl

theorem closeStep_ok (i p : ℕ) {r : Record} {rf : Record × BVForm} (h : StepOK r rf) :
    StepOK r (closeStep i p rf) ∧ nodeValue K (closeStep i p rf).1 (closeStep i p rf).2.node =
      NVal.closeOut K.A.dim i (r.program.word p).length (nodeValue K rf.1 rf.2.node) := by
  refine ⟨⟨h.1.trans ⟨_, rfl⟩, by simp [closeStep, Record.pushExprs_length]⟩, ?_⟩
  have := push_last_value K rf.1 [.close rf.2.map i p] (.close rf.2.node i p)
  simp only [List.singleton_append, List.length_singleton] at this
  show nodeValue K (rf.1.pushExprs [.close rf.2.map i p, .close rf.2.node i p]) (rf.1.exprs.length + 1) = _
  rw [this]
  show NVal.closeOut K.A.dim i (rf.1.program.word p).length (nodeValue K (rf.1.pushExprs [_]) rf.2.node) = _
  rw [nodeValue_pushExprs_lt K _ _ h.2, h.1.program]

theorem scalarStep_ok (c : ℕ) {r : Record} {rf : Record × BVForm} (h : StepOK r rf) :
    StepOK r (scalarStep c rf) ∧ nodeValue K (scalarStep c rf).1 (scalarStep c rf).2.node =
      NVal.smul (K.const c) (nodeValue K rf.1 rf.2.node) := by
  refine ⟨⟨h.1.trans ⟨_, rfl⟩, by simp [scalarStep, Record.pushExprs_length]⟩, ?_⟩
  have := push_last_value K rf.1 [.scalar c rf.2.map] (.scalar c rf.2.node)
  simp only [List.singleton_append, List.length_singleton] at this
  show nodeValue K (rf.1.pushExprs [.scalar c rf.2.map, .scalar c rf.2.node]) (rf.1.exprs.length + 1) = _
  rw [this]
  show NVal.smul (K.const c) (nodeValue K (rf.1.pushExprs [_]) rf.2.node) = _
  rw [nodeValue_pushExprs_lt K _ _ h.2]

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotStep_ok (p k : ℕ) {r : Record} {rf : Record × BVForm} (h : StepOK r rf) :
    StepOK r (rotStep ops p k rf) ∧
      nodeValue K (rotStep ops p k rf).1 (rotStep ops p k rf).2.node =
        NVal.rotateOut k (nodeValue K rf.1 rf.2.node) := by
  refine ⟨⟨h.1.trans ⟨_, rfl⟩, by simp [rotStep, rotateForm, rotateNodes, Record.pushExprs_length]⟩, ?_⟩
  have e : rotateNodes ops rf.1 rf.2 p k = [rotSideNode ops true (rf.1.program.word p) p rf.2.right,
      rotSideNode ops false (rf.1.program.word p) p rf.2.left, .rotMap rf.1.exprs.length (rf.1.exprs.length + 1)
        rf.2.map k, .scalar (ops.rotConst rf.2.right rf.2.left (rf.1.program.word p)) (rf.1.exprs.length + 2)] ++
      [.rotate rf.2.node k] := rfl
  show nodeValue K (rf.1.pushExprs (rotateNodes ops rf.1 rf.2 p k)) (rf.1.exprs.length + 4) = _
  rw [e, show rf.1.exprs.length + 4 = rf.1.exprs.length + 4 from rfl]
  have := push_last_value K rf.1 [rotSideNode ops true (rf.1.program.word p) p rf.2.right,
      rotSideNode ops false (rf.1.program.word p) p rf.2.left, .rotMap rf.1.exprs.length (rf.1.exprs.length + 1)
        rf.2.map k, .scalar (ops.rotConst rf.2.right rf.2.left (rf.1.program.word p)) (rf.1.exprs.length + 2)]
    (.rotate rf.2.node k)
  simp only [List.length_cons, List.length_nil] at this
  rw [this]
  show NVal.rotateOut k (nodeValue K (rf.1.pushExprs _) rf.2.node) = _
  rw [nodeValue_pushExprs_lt K _ _ h.2]

theorem juxtStep_ok (f₁ : BVForm) {r : Record} {rf : Record × BVForm} (h : StepOK r rf)
    (h₁ : f₁.node < r.exprs.length) :
    StepOK r (juxtStep banks base₀ ops f₁ rf) ∧
      nodeValue K (juxtStep banks base₀ ops f₁ rf).1 (juxtStep banks base₀ ops f₁ rf).2.node =
        (nodeValue K rf.1 f₁.node).tensor (nodeValue K rf.1 rf.2.node) := by
  have hl := h.1.length_le
  refine ⟨⟨h.1.trans ⟨_ :: _, rfl⟩, by simp [juxtStep, juxtNodes, Record.pushExprs_length]⟩, ?_⟩
  set e₀ := ENode.fixedMap (ops.gatherTag f₁.right f₁.left rf.2.right rf.2.left)
    (bankNodes banks base₀ (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left)
      (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left))
    (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ rf.2.right rf.2.left)
  set r₁ := rf.1.pushExpr e₀
  have hr₁ : r₁.exprs.length = rf.1.exprs.length + 1 := by simp [r₁]
  show nodeValue K (r₁.pushExprs (juxtNodes r₁.exprs.length f₁ rf.2 rf.1.exprs.length
    (ops.gatherConst f₁.right f₁.left rf.2.right rf.2.left))) (r₁.exprs.length + 3) = _
  have e : juxtNodes r₁.exprs.length f₁ rf.2 rf.1.exprs.length (ops.gatherConst f₁.right f₁.left rf.2.right rf.2.left) =
      [.mtensor f₁.map rf.2.map, .mcomp rf.1.exprs.length r₁.exprs.length,
        .scalar (ops.gatherConst f₁.right f₁.left rf.2.right rf.2.left) (r₁.exprs.length + 1)] ++
      [.juxt f₁.node rf.2.node] := rfl
  rw [e]
  have := push_last_value K r₁ [.mtensor f₁.map rf.2.map, .mcomp rf.1.exprs.length r₁.exprs.length,
        .scalar (ops.gatherConst f₁.right f₁.left rf.2.right rf.2.left) (r₁.exprs.length + 1)] (.juxt f₁.node rf.2.node)
  simp only [List.length_cons, List.length_nil] at this
  rw [this]
  show (nodeValue K (r₁.pushExprs _) f₁.node).tensor (nodeValue K (r₁.pushExprs _) rf.2.node) = _
  have hf₁ : f₁.node < r₁.exprs.length := by rw [hr₁]; omega
  have hf₂ : rf.2.node < r₁.exprs.length := by rw [hr₁]; have := h.2; omega
  rw [nodeValue_pushExprs_lt K _ _ hf₁, nodeValue_pushExprs_lt K _ _ hf₂,
    nodeValue_pushExpr_lt K _ _ (by omega), nodeValue_pushExpr_lt K _ _ h.2]

end Steps

/-! ## The values of the sectors, pairs and faces -/

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable (K : RecordKit) {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- **The sector of a corner written with its form has the value of its tree.** -/
theorem sectorStep_val (s : Bool) (key m o k : ℕ) (r : Record) :
    StepOK r (sectorStep C x wt ops B banks s key m o k r) ∧
      nodeValue K (sectorStep C x wt ops B banks s key m o k r).1 (sectorStep C x wt ops B banks s key m o k r).2.node =
        (sectorTreeN C s key m o k).efVal K r.program := by
  unfold sectorStep sectorTreeN
  split_ifs with h1 h0 h2
  · exact boxStep_ok K banks _ _ _ _ _ _ r
  · exact cupStep_ok K _ r
  · obtain ⟨hb, vb⟩ := boxStep_ok K banks (bankBase C x wt) (B.sR s m (k + 1)) (B.sL s m (k + 1))
      (B.sTag s m (k + 1)) (C.split s (k + 1)) [o + k + 1, keepDual m o k, o + m + k] r
    obtain ⟨hr, vr⟩ := rotStep_ok K ops (o + m + (k + 1)) 1 hb
    exact ⟨hr, by rw [vr, vb]; rfl⟩
  · obtain ⟨hb, vb⟩ := boxStep_ok K banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
      [o + m, keepDual m o k, o + 2 * m - 1] r
    obtain ⟨ha, va⟩ := rotStep_ok K ops (o + 2 * m) 1 hb
    set a := rotStep ops (o + 2 * m) 1
      (boxStep banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r)
    obtain ⟨hb', vb'⟩ := boxStep_ok K banks (bankBase C x wt) (B.wR key) (B.wL key) (B.wTag key) (C.wbox key)
      [o + 2 * m, o] a.1
    have hb'' : StepOK a.1 (boxStep banks (bankBase C x wt) (B.wR key) (B.wL key) (B.wTag key) (C.wbox key)
        [o + 2 * m, o] a.1) := hb'
    obtain ⟨hj, vj⟩ := juxtStep_ok K banks (bankBase C x wt) ops a.2 hb'' ha.2
    have hj' : StepOK r (juxtStep banks (bankBase C x wt) ops a.2 (boxStep banks (bankBase C x wt) (B.wR key)
        (B.wL key) (B.wTag key) (C.wbox key) [o + 2 * m, o] a.1)) := ⟨ha.1.trans hj.1, hj.2⟩
    obtain ⟨hc, vc⟩ := closeStep_ok K 2 (o + m) hj'
    refine ⟨hc, ?_⟩
    rw [vc, vj, hb''.1.value K ha.2, va, vb, vb']
    simp only [ha.1.program]
    rfl

theorem dartStep_val (d : Fin (board D x).dartCount) (r : Record) :
    StepOK r (dartStep C x wt ops B banks d r) ∧
      nodeValue K (dartStep C x wt ops B banks d r).1 (dartStep C x wt ops B banks d r).2.node =
        (dartTree C x wt d).efVal K r.program :=
  sectorStep_val C x wt K ops B banks (shoreSide (dartSite x d)) (wt (dartSite x d)) (halfDegree x (dartSite x d))
    (siteOffset x (dartSite x d)) (sectorIndex x d) r

/-- **A pair of sectors written with its form has the value of its tree.** -/
theorem pairStep_val (dR dL : Fin (board D x).dartCount) (r : Record) :
    StepOK r (pairStep C x wt ops B banks dR dL r) ∧
      nodeValue K (pairStep C x wt ops B banks dR dL r).1 (pairStep C x wt ops B banks dR dL r).2.node =
        (pairTree C x wt dR dL).efVal K r.program := by
  obtain ⟨hb, vb⟩ := boxStep_ok K banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r
  obtain ⟨he, ve⟩ := rotStep_ok K ops (dartKeepDual x dR) 1 hb
  set e := rotStep ops (dartKeepDual x dR) 1
    (boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r)
  obtain ⟨hsR, vsR⟩ := dartStep_val C x wt K ops B banks dR e.1
  obtain ⟨hj₁, vj₁⟩ := juxtStep_ok K banks (bankBase C x wt) ops e.2 hsR he.2
  obtain ⟨hc₁, vc₁⟩ := closeStep_ok K 1 (dartKeep x dR) (⟨he.1.trans hj₁.1, hj₁.2⟩ :
    StepOK r (juxtStep banks (bankBase C x wt) ops e.2 (dartStep C x wt ops B banks dR e.1)))
  obtain ⟨hr₁, vr₁⟩ := rotStep_ok K ops (dartKeepDual x dL) 1 hc₁
  set r₁ := rotStep ops (dartKeepDual x dL) 1
    (closeStep 1 (dartKeep x dR) (juxtStep banks (bankBase C x wt) ops e.2 (dartStep C x wt ops B banks dR e.1)))
  obtain ⟨hsL, vsL⟩ := dartStep_val C x wt K ops B banks dL r₁.1
  obtain ⟨hj₂, vj₂⟩ := juxtStep_ok K banks (bankBase C x wt) ops r₁.2 hsL hr₁.2
  obtain ⟨hc₂, vc₂⟩ := closeStep_ok K (dartItems x dR).length (dartKeep x dL) (⟨hr₁.1.trans hj₂.1, hj₂.2⟩ :
    StepOK r (juxtStep banks (bankBase C x wt) ops r₁.2 (dartStep C x wt ops B banks dL r₁.1)))
  refine ⟨hc₂, ?_⟩
  show nodeValue K (closeStep (dartItems x dR).length (dartKeep x dL)
    (juxtStep banks (bankBase C x wt) ops r₁.2 (dartStep C x wt ops B banks dL r₁.1))).1
    (closeStep (dartItems x dR).length (dartKeep x dL)
    (juxtStep banks (bankBase C x wt) ops r₁.2 (dartStep C x wt ops B banks dL r₁.1))).2.node = _
  rw [vc₂, vj₂, hsL.1.value K hr₁.2, vr₁, vc₁, vj₁, hsR.1.value K he.2, ve, vb, vsL, vsR, hr₁.1.program,
    he.1.program]
  rfl

theorem pairsRest_val : ∀ (l : List (Fin (board D x).dartCount)) (t : ETree) (r : Record) (rf : Record × BVForm),
    StepOK r rf → nodeValue K rf.1 rf.2.node = t.efVal K r.program →
    StepOK r (pairsRest C x wt ops B banks l rf) ∧
      nodeValue K (pairsRest C x wt ops B banks l rf).1 (pairsRest C x wt ops B banks l rf).2.node =
        ((pairTrees C x wt l).foldl ETree.juxt t).efVal K r.program
  | dR :: dL :: l, t, r, rf, h, v => by
    obtain ⟨hp, vp⟩ := pairStep_val C x wt K ops B banks dR dL rf.1
    obtain ⟨hj, vj⟩ := juxtStep_ok K banks (bankBase C x wt) ops rf.2 hp h.2
    have := pairsRest_val l (t.juxt (pairTree C x wt dR dL)) r _ ⟨h.1.trans hj.1, hj.2⟩ (by
      rw [vj, hp.1.value K h.2, v, vp, h.1.program]; rfl)
    simpa [pairsRest, pairTrees] using this
  | [], t, r, rf, h, v => by simpa [pairsRest, pairTrees] using And.intro h v
  | [_], t, r, rf, h, v => by simpa [pairsRest, pairTrees] using And.intro h v

/-- **The content of a face written with its form has the value of its tree.** -/
theorem faceStep_val (d : Fin (board D x).dartCount) (r : Record) :
    StepOK r (faceStep C x wt ops B banks d r) ∧
      nodeValue K (faceStep C x wt ops B banks d r).1 (faceStep C x wt ops B banks d r).2.node =
        (faceTree C x wt d).efVal K r.program := by
  unfold faceStep faceTree
  cases h : (faceWalk x d).reverse with
  | nil => exact boxStep_ok K banks _ _ _ _ _ _ r
  | cons dR l =>
    cases l with
    | nil => exact boxStep_ok K banks _ _ _ _ _ _ r
    | cons dL l =>
      obtain ⟨hp, vp⟩ := pairStep_val C x wt K ops B banks dR dL r
      have := pairsRest_val C x wt K ops B banks l (pairTree C x wt dR dL) r _ hp vp
      simpa [pairTrees, juxtAll] using this

theorem scalarsStep_val : ∀ (cs : List ℕ) (t : ETree) (r : Record) (rf : Record × BVForm),
    StepOK r rf → nodeValue K rf.1 rf.2.node = t.efVal K r.program →
    StepOK r (scalarsStep cs rf) ∧ nodeValue K (scalarsStep cs rf).1 (scalarsStep cs rf).2.node =
      (withScalars t cs).efVal K r.program
  | [], t, r, rf, h, v => ⟨h, v⟩
  | c :: cs, t, r, rf, h, v => by
    obtain ⟨hs, vs⟩ := scalarStep_ok K c h
    have := scalarsStep_val cs (ETree.scalar c t) r _ hs (by rw [vs, v]; rfl)
    unfold scalarsStep withScalars at this ⊢
    simpa using this


/-- **The inner faces written with their forms**: each face lists its walk, the items of its darts and the node of
its content, and the content has the value of the tree of the face. -/
theorem facesStep_val : ∀ (ds : List (Fin (board D x).dartCount)) (r : Record),
    Extends r (facesStep C x wt ops B banks false ds r).1 ∧
      List.Forall₂ (fun (f : List ℕ × List (List RItem) × ℕ) d =>
        f.1 = (faceWalk x d).map Fin.val ∧ f.2.1 = (faceWalk x d).map (dartItems x) ∧
          f.2.2 < (facesStep C x wt ops B banks false ds r).1.exprs.length ∧
          nodeValue K (facesStep C x wt ops B banks false ds r).1 f.2.2 = (faceTree C x wt d).efVal K r.program)
        (facesStep C x wt ops B banks false ds r).2.1 ds
  | [], r => ⟨Extends.refl r, by simp [facesStep]⟩
  | d :: ds, r => by
    obtain ⟨hf, vf⟩ := faceStep_val C x wt K ops B banks d r
    obtain ⟨hrest, frest⟩ := facesStep_val ds (faceStep C x wt ops B banks d r).1
    have hprog := hf.1.program
    refine ⟨hf.1.trans (by simpa [facesStep] using hrest), ?_⟩
    simp only [facesStep, Bool.false_eq_true, if_false]
    refine .cons ⟨rfl, rfl, by have := hrest.length_le; have := hf.2; simp only; omega,
      by simp only; rw [hrest.value K hf.2, vf]⟩ ?_
    exact frest.imp fun f e h => ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2, hprog]⟩

/-- The forms stored by `facesStep` are those of the contents of its faces. -/
theorem facesStep_forms : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    (facesStep C x wt ops B banks first ds r).2.2.map BVForm.node =
      (facesStep C x wt ops B banks first ds r).2.1.map fun f => f.2.2
  | _, [], r => rfl
  | first, d :: ds, r => by
    simp only [facesStep, List.map_cons]
    rw [facesStep_forms false ds]

/-- **The faces of `D₀` written with their forms**, the first with the fixed scalars of the entrance. -/
theorem facesStep_first_val (d : Fin (board D x).dartCount) (ds : List (Fin (board D x).dartCount)) (r : Record) :
    Extends r (facesStep C x wt ops B banks true (d :: ds) r).1 ∧
      ∃ root rest₀, (facesStep C x wt ops B banks true (d :: ds) r).2.1 =
          ((faceWalk x d).map Fin.val, (faceWalk x d).map (dartItems x), root) :: rest₀ ∧
        root < (facesStep C x wt ops B banks true (d :: ds) r).1.exprs.length ∧
        nodeValue K (facesStep C x wt ops B banks true (d :: ds) r).1 root =
          (withScalars (faceTree C x wt d) (entranceScalars C x wt)).efVal K r.program ∧
        List.Forall₂ (fun (f : List ℕ × List (List RItem) × ℕ) e =>
          f.1 = (faceWalk x e).map Fin.val ∧ f.2.1 = (faceWalk x e).map (dartItems x) ∧
            f.2.2 < (facesStep C x wt ops B banks true (d :: ds) r).1.exprs.length ∧
            nodeValue K (facesStep C x wt ops B banks true (d :: ds) r).1 f.2.2 =
              (faceTree C x wt e).efVal K r.program) rest₀ ds := by
  obtain ⟨hf, vf⟩ := faceStep_val C x wt K ops B banks d r
  obtain ⟨hs, vs⟩ := scalarsStep_val K (entranceScalars C x wt) (faceTree C x wt d) r _ hf vf
  set rf := scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
  obtain ⟨hrest, frest⟩ := facesStep_val C x wt K ops B banks ds rf.1
  have hprog := hs.1.program
  have e1 : (facesStep C x wt ops B banks true (d :: ds) r).1 = (facesStep C x wt ops B banks false ds rf.1).1 := rfl
  rw [e1]
  refine ⟨hs.1.trans hrest, rf.2.node, _, rfl, by have := hrest.length_le; have := hs.2; omega,
    by rw [hrest.value K hs.2, vs], frest.imp fun f e h => ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2, hprog]⟩⟩

end Instance

end SymPlGH.Paper.Section14Record
