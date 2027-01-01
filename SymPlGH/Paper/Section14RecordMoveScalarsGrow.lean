module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Spec
public import SymPlGH.Paper.Section14RecordMoveShadedForms

/-!
# The fixed scalars written by the steps on the contents of faces (proof of Lemma 14.23)

A step on a record that appends nodes to its expressions, whose fixed scalars lie below `m`, grows the expressions
below `m` (`ExprsGrow`); such steps compose (`ExprsGrow.trans`), and a move made of them writes no fixed scalar
beyond `m` (`moveSpecScalars_of_grow`). The fixed scalars of the operations of the kit on forms are those of the
rotations (`rotConst`), of the gathering maps (`gatherConst`) and of the number of colours (`qConst`)
(`KitFormOps.ConstsBelow`). The rotations of a content, the cups and the closings grow the expressions below a bound
of these scalars, and so does the shaded bigon with its stored forms (`sbF_scalars`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Lists of nodes -/

@[simp] theorem scalarsBelow_nil (m : ℕ) : ScalarsBelow m [] := fun e he => by simp at he

theorem scalarsBelow_cons {m : ℕ} {e : ENode} {l : List ENode} :
    ScalarsBelow m (e :: l) ↔ (∀ c a, e = .scalar c a → c < m) ∧ ScalarsBelow m l := by
  constructor
  · intro h
    exact ⟨h e (by simp), fun e' he' => h e' (by simp [he'])⟩
  · rintro ⟨h₁, h₂⟩ e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact h₁
    · exact h₂ e' he'

theorem scalarsBelow_append {m : ℕ} {l₁ l₂ : List ENode} :
    ScalarsBelow m (l₁ ++ l₂) ↔ ScalarsBelow m l₁ ∧ ScalarsBelow m l₂ := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h₁, h₂⟩ e he
    rcases List.mem_append.1 he with he | he
    · exact h₁ e he
    · exact h₂ e he

theorem ScalarsBelow.mono {m m' : ℕ} {l : List ENode} (h : ScalarsBelow m l) (hm : m ≤ m') : ScalarsBelow m' l :=
  fun e he c a hea => lt_of_lt_of_le (h e he c a hea) hm

/-! ## Growing the expressions -/

/-- **The expressions of `r'` grow those of `r` below `m`**: they are those of `r` followed by nodes whose fixed
scalars lie below `m`. -/
def ExprsGrow (m : ℕ) (r r' : Record) : Prop := ∃ l, r'.exprs = r.exprs ++ l ∧ ScalarsBelow m l

namespace ExprsGrow

variable {m : ℕ} {r₁ r₂ r₃ : Record}

theorem refl (m : ℕ) (r : Record) : ExprsGrow m r r := ⟨[], by simp, scalarsBelow_nil m⟩

theorem of_exprs (h : r₂.exprs = r₁.exprs) : ExprsGrow m r₁ r₂ := ⟨[], by simp [h], scalarsBelow_nil m⟩

theorem trans (h₁ : ExprsGrow m r₁ r₂) (h₂ : ExprsGrow m r₂ r₃) : ExprsGrow m r₁ r₃ := by
  obtain ⟨l₁, e₁, s₁⟩ := h₁
  obtain ⟨l₂, e₂, s₂⟩ := h₂
  exact ⟨l₁ ++ l₂, by rw [e₂, e₁, List.append_assoc], scalarsBelow_append.2 ⟨s₁, s₂⟩⟩

/-- The last step first. -/
theorem back (h₂ : ExprsGrow m r₂ r₃) (h₁ : ExprsGrow m r₁ r₂) : ExprsGrow m r₁ r₃ := h₁.trans h₂

theorem congr_left (h : r₂.exprs = r₁.exprs) (g : ExprsGrow m r₂ r₃) : ExprsGrow m r₁ r₃ :=
  (of_exprs h).trans g

theorem congr_right (h : r₃.exprs = r₂.exprs) (g : ExprsGrow m r₁ r₂) : ExprsGrow m r₁ r₃ :=
  g.trans (of_exprs h)

theorem mono {m' : ℕ} (g : ExprsGrow m r₁ r₂) (hm : m ≤ m') : ExprsGrow m' r₁ r₂ := by
  obtain ⟨l, e, s⟩ := g
  exact ⟨l, e, s.mono hm⟩

theorem pushExprs (r : Record) {l : List ENode} (h : ScalarsBelow m l) : ExprsGrow m r (r.pushExprs l) :=
  ⟨l, by rw [Record.pushExprs_eq], h⟩

/-- A fixed scalar of the grown expressions is one of the old expressions or lies below `m`. -/
theorem scalar_mem (g : ExprsGrow m r₁ r₂) {e : ENode} (he : e ∈ r₂.exprs) {c a : ℕ} (hea : e = .scalar c a) :
    e ∈ r₁.exprs ∨ c < m := by
  obtain ⟨l, el, sl⟩ := g
  rw [el] at he
  rcases List.mem_append.1 he with he | he
  · exact Or.inl he
  · exact Or.inr (sl e he c a hea)

end ExprsGrow

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt'.dim ℂ}

/-- **A move that grows the expressions below `m` writes no new fixed scalar beyond `m`.** -/
theorem moveSpecScalars_of_grow {kind : MoveKind} {op : Record → ℕ → Option Record} {m : ℕ}
    (h : ∀ r r' d, op r d = some r' → ExprsGrow m r r') :
    MoveSpecScalars D K' Kt' letters' decs PM kind op m := by
  intro x r r' d _ _ hop e he c a hea
  exact (h r r' d hop).scalar_mem he hea

end Clauses

/-! ## The fixed scalars of the operations of the kit on forms -/

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The fixed scalars of the operations of the kit on forms lie below `m`**: those of the rotations, of the
gathering maps and of the number of colours. -/
structure KitFormOps.ConstsBelow (ops : KitFormOps K Kt letters bank Gen) (m : ℕ) : Prop where
  rot : ∀ R L Q, ops.rotConst R L Q < m
  gather : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ < m
  q : ops.qConst < m

/-! ## The steps on a content -/

variable (ops : KitFormOps K Kt letters bank Gen) {m : ℕ}

theorem rotFace_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (r : Record) (fi p k : ℕ) :
    ExprsGrow m r (r.rotFace ops fi p k) :=
  rotFace_exprs_append ops hm r fi p k

theorem rotItemFace_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (r : Record) (fi : ℕ) (it : Item) :
    ExprsGrow m r (r.rotItemFace ops fi it) := by
  rcases it with ⟨p, _ | _⟩ | a
  · exact ExprsGrow.congr_left rfl (rotFace_grow ops hm _ _ _ _)
  · exact rotFace_grow ops hm _ _ _ _
  · exact ExprsGrow.congr_left rfl (rotFace_grow ops hm _ _ _ _)

theorem rotItems_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (fi : ℕ) :
    ∀ (its : List Item) (r : Record), ExprsGrow m r (Record.rotItems ops fi its r)
  | [], r => ExprsGrow.refl m r
  | it :: its, r => (rotItemFace_grow ops hm r fi it).trans (rotItems_grow hm fi its _)

theorem cupFace_grow (r : Record) (P fi pos : ℕ) : ExprsGrow m r (r.cupFace P fi pos) := by
  unfold Record.cupFace
  split
  · exact ExprsGrow.refl m r
  · refine ExprsGrow.congr_right rfl (ExprsGrow.pushExprs r ?_)
    simp [scalarsBelow_cons]

theorem cupsAt_grow (P fi : ℕ) : ∀ (ps : List ℕ) (r : Record), ExprsGrow m r (Record.cupsAt P fi ps r)
  | [], r => ExprsGrow.refl m r
  | pos :: ps, r => (cupFace_grow r P fi pos).trans (cupsAt_grow P fi ps _)

theorem sbCupsP_grow (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (r : Record), ExprsGrow m r (Record.sbCupsP fi ws l pos r)
  | [], _, r => ExprsGrow.refl m r
  | _ :: l, pos, r => (cupFace_grow r _ fi pos).trans (sbCupsP_grow fi ws l _ _)

theorem sbWrapF_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (fi : ℕ) (l : List ℕ) :
    ∀ (o : Option ℕ) (r : Record), ExprsGrow m r (Record.sbWrapF ops fi l o r)
  | none, r => ExprsGrow.refl m r
  | some _, r => (sbCupsP_grow fi r.program l 0 r).trans (rotItems_grow ops hm fi _ _)

theorem juxtNodes_scalarsBelow (n : ℕ) (f₁ f₂ : BVForm) (g ci : ℕ) (h : ci < m) :
    ScalarsBelow m (juxtNodes n f₁ f₂ g ci) := by
  simp only [juxtNodes, scalarsBelow_cons, scalarsBelow_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro c a hea <;> simp only [reduceCtorEq, ENode.scalar.injEq] at hea
  rw [← hea.1]; exact h

theorem sbJuxt_grow (hg : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ < m) (r : Record) (fB fD : ℕ) :
    ExprsGrow m r (r.sbJuxt ops fB fD) := by
  unfold Record.sbJuxt
  split
  · next f₁ f₂ _ _ =>
      refine ExprsGrow.congr_right rfl (ExprsGrow.congr_left rfl (ExprsGrow.pushExprs _ ?_))
      refine scalarsBelow_append.2 ⟨?_, juxtNodes_scalarsBelow _ _ _ _ _ (hg _ _ _ _)⟩
      simp [scalarsBelow_cons]
  · exact ExprsGrow.refl m r

theorem dropFace_grow (r : Record) (fi : ℕ) : ExprsGrow m r (r.dropFace fi) := ExprsGrow.of_exprs rfl

theorem sbClose_grow (r : Record) (fi pos p : ℕ) (dual : Bool) : ExprsGrow m r (r.sbClose fi pos p dual) := by
  have h₀ : ExprsGrow m r (if dual then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split <;> exact ExprsGrow.of_exprs rfl
  unfold Record.sbClose
  dsimp only
  split
  · refine h₀.trans (ExprsGrow.congr_right rfl (ExprsGrow.pushExprs _ ?_))
    simp [scalarsBelow_cons]
  · exact h₀

theorem sbCloses_grow (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (r : Record), ExprsGrow m r (Record.sbCloses ws fi l its r)
  | [], _, r => ExprsGrow.refl m r
  | (_, p, _) :: rest, _, r => (sbClose_grow r fi _ p _).trans (sbCloses_grow ws fi rest _ _)

/-! ## The shaded bigon -/

theorem sbPipe_grow (hc : ops.ConstsBelow m) (r : Record) (d : ℕ) : ExprsGrow m r (r.sbPipe d ops) := by
  unfold Record.sbPipe
  dsimp only
  refine ExprsGrow.congr_left (r₂ := r.sbScratch d) rfl ?_
  exact (((((((rotItems_grow ops hc.rot 0 _ _).trans (rotItems_grow ops hc.rot 1 _ _)).trans
    (sbWrapF_grow ops hc.rot 0 _ _ _)).trans (sbWrapF_grow ops hc.rot 1 _ _ _)).trans
    (sbJuxt_grow ops hc.gather _ 1 0)).trans (dropFace_grow _ 0)).trans (rotItems_grow ops hc.rot 0 _ _)).trans
    (sbCloses_grow _ 0 _ _ _)

theorem sbF_grow (hc : ops.ConstsBelow m) (r : Record) (d : ℕ) : ExprsGrow m r (r.sbF d ops) :=
  ExprsGrow.congr_right rfl (sbPipe_grow ops hc r d)

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt'.dim ℂ}

/-- **The shaded bigon writes no new fixed scalar beyond `m`** (proof of Lemma 14.23) when the fixed scalars of the
operations of the kit on forms lie below `m`. -/
theorem sbF_scalars (hc : ops.ConstsBelow m) :
    MoveSpecScalars D K' Kt' letters' decs PM .shadedBigon (fun r d => some (r.sbF d ops)) m :=
  moveSpecScalars_of_grow fun r r' d hop => by
    simp only [Option.some.injEq] at hop
    subst hop
    exact sbF_grow ops hc r d

end Clauses

end SymPlGH.Paper.Section14Record
