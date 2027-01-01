module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFold
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkCapL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkWeight
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntrySizes

/-!
# The frames of the nodes along the walk at the lifts

See Section 12. The nodes reached from a root (`RowVisitsAt`) are the frames of kind
`0` of the walk at the lifts of the text (`wStepL`): every node is on top of the walk after some steps, at the token of
its root, with its offset, its right lift, its codes and its input selection (`visit_reached`), and every frame of kind
`0` on the stack along the run of the walk is the frame of a node reached from the root, with the flow condition of the
walk at the node (`trace_visits_fl`, `trace_visits`). The frame keeps the label of the move of the input separate: the
input selection of the node is the selected word of the frame moved by its label at the left lift of the input
(`VisitAt`). The walk fold at the lifts at the cap of the walk iterates the walk on any fuel (`walkFoldPL_run_walk`), so
the frames on top after `0, 1, …` steps are read off the fold on the prefixes of the fuel. A node is determined by the
token of its root (`RowVisitsAt.eq_of_end`), so the first frame of kind `0` at a token on top of the walk is the frame
of the node at that token (`visitFrameP`, `visitFrameP_run_visit_fl`, `visitFrameP_run_visit`), and at a token that is
the root of no node reached from the root it is the idle frame (`visitFrameProgram_run_idle`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)
open EvenProg (SubAt rootAt tokens_length_comp tokens_length_tensor tokens_length_pos)

/-! ## A node is determined by the token of its root -/

section Unique

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- The nodes reached with their first tokens, with all their data. -/
local notation "RVA" => RowVisitsAt code act inProgram outP ws AL HoutL carries island

/-- **A node reached from a root is the root, or reached from an arm of the root**, the first tokens of the second
arm numbered after the tokens of the first. -/
theorem RowVisitsAt.root_or_arm {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ} (h : RVA v₀ v q) :
    (v = v₀ ∧ q = 0) ∨
      (∃ f g, v₀.node = .comp f g ∧ (island (.comp f g) || occReadNode carries f g) = false ∧
        (RVA (v₀.compL AL f) v q ∨
          ∃ q', RVA (v₀.compR code act inProgram outP ws AL HoutL f g) v q' ∧ q = q' + f.tokens.length)) ∨
      (∃ f g, v₀.node = .tensor f g ∧
        (RVA (v₀.tensorL code act inProgram outP ws AL f g) v q ∨
          ∃ q', RVA (v₀.tensorR ws AL f g) v q' ∧ q = q' + f.tokens.length)) := by
  induction h with
  | root => exact Or.inl ⟨rfl, rfl⟩
  | @compL v f g q _ hn hi ih =>
      right
      rcases ih with ⟨rfl, rfl⟩ | ⟨f', g', hc, hi', hL | ⟨q', hR, rfl⟩⟩ | ⟨f', g', ht, hL | ⟨q', hR, rfl⟩⟩
      · exact Or.inl ⟨f, g, hn, hi, Or.inl RowVisitsAt.root⟩
      · exact Or.inl ⟨f', g', hc, hi', Or.inl (RowVisitsAt.compL hL hn hi)⟩
      · exact Or.inl ⟨f', g', hc, hi', Or.inr ⟨q', RowVisitsAt.compL hR hn hi, rfl⟩⟩
      · exact Or.inr ⟨f', g', ht, Or.inl (RowVisitsAt.compL hL hn hi)⟩
      · exact Or.inr ⟨f', g', ht, Or.inr ⟨q', RowVisitsAt.compL hR hn hi, rfl⟩⟩
  | @compR v f g q _ hn hi ih =>
      right
      rcases ih with ⟨rfl, rfl⟩ | ⟨f', g', hc, hi', hL | ⟨q', hR, rfl⟩⟩ | ⟨f', g', ht, hL | ⟨q', hR, rfl⟩⟩
      · exact Or.inl ⟨f, g, hn, hi, Or.inr ⟨0, RowVisitsAt.root, rfl⟩⟩
      · exact Or.inl ⟨f', g', hc, hi', Or.inl (RowVisitsAt.compR hL hn hi)⟩
      · exact Or.inl ⟨f', g', hc, hi', Or.inr ⟨q' + f.tokens.length, RowVisitsAt.compR hR hn hi, by omega⟩⟩
      · exact Or.inr ⟨f', g', ht, Or.inl (RowVisitsAt.compR hL hn hi)⟩
      · exact Or.inr ⟨f', g', ht, Or.inr ⟨q' + f.tokens.length, RowVisitsAt.compR hR hn hi, by omega⟩⟩
  | @tensorL v f g q _ hn ih =>
      right
      rcases ih with ⟨rfl, rfl⟩ | ⟨f', g', hc, hi', hL | ⟨q', hR, rfl⟩⟩ | ⟨f', g', ht, hL | ⟨q', hR, rfl⟩⟩
      · exact Or.inr ⟨f, g, hn, Or.inl RowVisitsAt.root⟩
      · exact Or.inl ⟨f', g', hc, hi', Or.inl (RowVisitsAt.tensorL hL hn)⟩
      · exact Or.inl ⟨f', g', hc, hi', Or.inr ⟨q', RowVisitsAt.tensorL hR hn, rfl⟩⟩
      · exact Or.inr ⟨f', g', ht, Or.inl (RowVisitsAt.tensorL hL hn)⟩
      · exact Or.inr ⟨f', g', ht, Or.inr ⟨q', RowVisitsAt.tensorL hR hn, rfl⟩⟩
  | @tensorR v f g q _ hn ih =>
      right
      rcases ih with ⟨rfl, rfl⟩ | ⟨f', g', hc, hi', hL | ⟨q', hR, rfl⟩⟩ | ⟨f', g', ht, hL | ⟨q', hR, rfl⟩⟩
      · exact Or.inr ⟨f, g, hn, Or.inr ⟨0, RowVisitsAt.root, rfl⟩⟩
      · exact Or.inl ⟨f', g', hc, hi', Or.inl (RowVisitsAt.tensorR hL hn)⟩
      · exact Or.inl ⟨f', g', hc, hi', Or.inr ⟨q' + f.tokens.length, RowVisitsAt.tensorR hR hn, by omega⟩⟩
      · exact Or.inr ⟨f', g', ht, Or.inl (RowVisitsAt.tensorR hL hn)⟩
      · exact Or.inr ⟨f', g', ht, Or.inr ⟨q' + f.tokens.length, RowVisitsAt.tensorR hR hn, by omega⟩⟩

/-- **A node reached from a root ends inside the root.** -/
theorem RowVisitsAt.end_le {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ} (h : RVA v₀ v q) :
    q + v.node.tokens.length ≤ v₀.node.tokens.length := by
  obtain ⟨vb, hs⟩ := h.subAt
  have := hs.bounds
  omega

/-- **Two nodes reached from a root whose subterms end at the same token are equal** (the token of the root of a
subterm is not a token of its arms). -/
theorem RowVisitsAt.eq_of_end : ∀ (s : CExpr S) (v₀ : RowVisit S H Z (fun z => (AL z).Sel) d), v₀.node = s →
    ∀ {v v' : RowVisit S H Z (fun z => (AL z).Sel) d} {q q' : ℕ}, RVA v₀ v q → RVA v₀ v' q' →
      q + v.node.tokens.length = q' + v'.node.tokens.length → v = v' ∧ q = q' := by
  intro s
  induction s
  case comp f g ihf ihg =>
    intro v₀ hv₀ v v' q q' h h' he
    have hl := tokens_length_comp f g
    have hf := tokens_length_pos f
    have hg := tokens_length_pos g
    have hn : v₀.node.tokens.length = f.tokens.length + g.tokens.length + 1 := by rw [hv₀, hl]
    rcases h.root_or_arm with ⟨rfl, rfl⟩ | ⟨f₁, g₁, hc, -, hL | ⟨q₁, hR, rfl⟩⟩ | ⟨f₁, g₁, ht, -⟩
    · rcases h'.root_or_arm with ⟨rfl, rfl⟩ | ⟨f₂, g₂, hc', -, hL' | ⟨q₂, hR', rfl⟩⟩ | ⟨f₂, g₂, ht', -⟩
      · exact ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj (hv₀.symm.trans hc')
        have := hL'.end_le
        exact absurd he (by simp only [RowVisit.compL] at this; omega)
      · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj (hv₀.symm.trans hc')
        have := hR'.end_le
        exact absurd he (by simp only [RowVisit.compR] at this; omega)
      · exact absurd (hv₀.symm.trans ht') (by simp)
    · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj (hv₀.symm.trans hc)
      have e1 := hL.end_le
      simp only [RowVisit.compL] at e1
      rcases h'.root_or_arm with ⟨rfl, rfl⟩ | ⟨f₂, g₂, hc', -, hL' | ⟨q₂, hR', rfl⟩⟩ | ⟨f₂, g₂, ht', -⟩
      · exact absurd he (by omega)
      · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj (hv₀.symm.trans hc')
        exact ihf _ rfl hL hL' he
      · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj (hv₀.symm.trans hc')
        have := tokens_length_pos v'.node
        exact absurd he (by omega)
      · exact absurd (hv₀.symm.trans ht') (by simp)
    · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj (hv₀.symm.trans hc)
      have e1 := hR.end_le
      simp only [RowVisit.compR] at e1
      have := tokens_length_pos v.node
      rcases h'.root_or_arm with ⟨rfl, rfl⟩ | ⟨f₂, g₂, hc', -, hL' | ⟨q₂, hR', rfl⟩⟩ | ⟨f₂, g₂, ht', -⟩
      · exact absurd he (by omega)
      · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj (hv₀.symm.trans hc')
        have := hL'.end_le
        simp only [RowVisit.compL] at this
        exact absurd he (by omega)
      · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj (hv₀.symm.trans hc')
        obtain ⟨rfl, rfl⟩ := ihg _ rfl hR hR' (by omega)
        exact ⟨rfl, rfl⟩
      · exact absurd (hv₀.symm.trans ht') (by simp)
    · exact absurd (hv₀.symm.trans ht) (by simp)
  case tensor f g ihf ihg =>
    intro v₀ hv₀ v v' q q' h h' he
    have hl := tokens_length_tensor f g
    have hf := tokens_length_pos f
    have hg := tokens_length_pos g
    have hn : v₀.node.tokens.length = f.tokens.length + g.tokens.length + 1 := by rw [hv₀, hl]
    rcases h.root_or_arm with ⟨rfl, rfl⟩ | ⟨f₁, g₁, hc, -⟩ | ⟨f₁, g₁, ht, hL | ⟨q₁, hR, rfl⟩⟩
    · rcases h'.root_or_arm with ⟨rfl, rfl⟩ | ⟨f₂, g₂, hc', -⟩ | ⟨f₂, g₂, ht', hL' | ⟨q₂, hR', rfl⟩⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd (hv₀.symm.trans hc') (by simp)
      · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj (hv₀.symm.trans ht')
        have := hL'.end_le
        exact absurd he (by simp only [RowVisit.tensorL] at this; omega)
      · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj (hv₀.symm.trans ht')
        have := hR'.end_le
        exact absurd he (by simp only [RowVisit.tensorR] at this; omega)
    · exact absurd (hv₀.symm.trans hc) (by simp)
    · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj (hv₀.symm.trans ht)
      have e1 := hL.end_le
      simp only [RowVisit.tensorL] at e1
      rcases h'.root_or_arm with ⟨rfl, rfl⟩ | ⟨f₂, g₂, hc', -⟩ | ⟨f₂, g₂, ht', hL' | ⟨q₂, hR', rfl⟩⟩
      · exact absurd he (by omega)
      · exact absurd (hv₀.symm.trans hc') (by simp)
      · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj (hv₀.symm.trans ht')
        exact ihf _ rfl hL hL' he
      · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj (hv₀.symm.trans ht')
        have := tokens_length_pos v'.node
        exact absurd he (by omega)
    · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj (hv₀.symm.trans ht)
      have e1 := hR.end_le
      simp only [RowVisit.tensorR] at e1
      have := tokens_length_pos v.node
      rcases h'.root_or_arm with ⟨rfl, rfl⟩ | ⟨f₂, g₂, hc', -⟩ | ⟨f₂, g₂, ht', hL' | ⟨q₂, hR', rfl⟩⟩
      · exact absurd he (by omega)
      · exact absurd (hv₀.symm.trans hc') (by simp)
      · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj (hv₀.symm.trans ht')
        have := hL'.end_le
        simp only [RowVisit.tensorL] at this
        exact absurd he (by omega)
      · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj (hv₀.symm.trans ht')
        obtain ⟨rfl, rfl⟩ := ihg _ rfl hR hR' (by omega)
        exact ⟨rfl, rfl⟩
  all_goals
    intro v₀ hv₀ v v' q q' h h' _
    rcases h.root_or_arm with ⟨rfl, rfl⟩ | ⟨f₁, g₁, hc, -⟩ | ⟨f₁, g₁, ht, -⟩
    · rcases h'.root_or_arm with ⟨rfl, rfl⟩ | ⟨f₂, g₂, hc', -⟩ | ⟨f₂, g₂, ht', -⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd (hv₀.symm.trans hc') (by simp)
      · exact absurd (hv₀.symm.trans ht') (by simp)
    · exact absurd (hv₀.symm.trans hc) (by simp)
    · exact absurd (hv₀.symm.trans ht) (by simp)

end Unique

end SymPlGH.Evaluation.Odd.Record

/-! ## The frames of the nodes along the walk at the lifts -/

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section Frames

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} (AL : Z → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)
  (v₀ : RowVisit S H Z (fun z => (AL z).Sel) d) (z : Z) (Inv : (AL z).Sel → Prop) (y : List (Fin d))
  {St : Type} (enc : (AL z).Sel → St)

/-- **A node held by a frame of the walk at the lifts**, at the first token `q` of its subterm, the offset `vb` of its
variables, the state `st` and the selected word `σ` of the frame: its subterm sits there in the root, the lift of the
state is its right lift, the word has the invariant and, moved by the label of the state at the left lift of the input
of the node, is its input selection, and its codes are the part of the tuple at its variables. -/
def VisitAt (v : RowVisit S H Z (fun z => (AL z).Sel) d) (q vb : ℕ) (st : LiftSt H R.Perms) (σ : (AL z).Sel) :
    Prop :=
  SubAt v₀.node 0 0 v.node q vb ∧ st.1 = v.ρ ∧ Inv σ ∧
    (AL z).move st.2.1 (permLift (inProgram v.node) st.1) σ = v.σ z ∧ yseg y vb v.node = v.y z

/-- **The frame of a node reached from the root** (`RowVisitsAt`): of kind `0` at the token of the root of its subterm,
with its offset, holding the node (`VisitAt`). -/
def NodeFrame (fr : WFrame (LiftSt H R.Perms) St) : Prop :=
  ∃ v q, RowVisitsAt code act inProgram outP ws AL HoutL carries isIslandC v₀ v q ∧
    ∃ vb st σ, fr = (0, rootAt q v.node, vb, v.off, st, enc σ) ∧ VisitAt inProgram AL v₀ z Inv y v q vb st σ

/-- **The frame of a node reached from the root with its flow condition**: the frame of the node (`NodeFrame`) whose
state and word satisfy the flow condition of the walk at the node (`FlowIL`). -/
def NodeFrameFL (C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Prop)
    (C' : CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → Prop) (lift : Fin n → H)
    (fr : WFrame (LiftSt H R.Perms) St) : Prop :=
  ∃ v q, RowVisitsAt code act inProgram outP ws AL HoutL carries isIslandC v₀ v q ∧
    ∃ vb st σ, fr = (0, rootAt q v.node, vb, v.off, st, enc σ) ∧ VisitAt inProgram AL v₀ z Inv y v q vb st σ ∧
      FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift v.node (yseg y vb v.node) v.off st.1
        st.2.1 st.2.2 σ

variable {code act inProgram outP ws AL HoutL carries isIslandC v₀ z Inv y enc}
  {T : EvenTables M hsize Λ val}
  {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Fin M.blocks → T.Entry}
  {C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Prop}
  {C' : CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → Prop} {lift : Fin n → H}
  {tag : ℕ → ℕ} {start nV iL : ℕ → ℕ} {inPT outPT : ℕ → H} {topT : ℕ → H → R.Perms} {island occR : ℕ → Bool}
  {leafR leafO : ℕ → ℕ → ℕ → LiftSt H R.Perms → St → (Fin M.blocks → T.Entry) × St × ℕ}
  {islandCol : ℕ → ℕ → ℕ → LiftSt H R.Perms → St → St → Fin M.blocks → T.Entry}
  {tk dr : St → ℕ → St} {mvS : R.Perms → H → St → St} {ct : St → St → St}

/-- The walk at the lifts with all its data. -/
local notation "WL" => wStepL act start inPT outPT topT mvS tag nV iL island occR leafR leafO islandCol tk dr ct
  (compCol T) (tensCol T) (noneCol T)

/-- The flow conditions of the walk at the lifts. -/
local notation "FL" => FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift

/-- **The first arm of a composite off the island cores and the occurrences read at their outputs**: one step of the
walk puts its frame, at the state and the word of the composite, on top. -/
theorem visit_compL
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR v₀.node)
    {u : RowVisit S H Z (fun z => (AL z).Sel) d} {q vb : ℕ} {st : LiftSt H R.Perms} {σ : (AL z).Sel}
    {f g : CExpr S} (hn : u.node = .comp f g) (hi : (isIslandC (.comp f g) || occReadNode carries f g) = false)
    (hu : VisitAt inProgram AL v₀ z Inv y u q vb st σ) (hfl : FL u.node (yseg y vb u.node) u.off st.1 st.2.1 st.2.2 σ)
    (K : List (WFrame (LiftSt H R.Perms) St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)) :
    WL ((0, rootAt q u.node, vb, u.off, st, enc σ) :: K, Rs) =
        ((0, rootAt q f, vb, u.off, st, enc σ) :: (1, rootAt q u.node, vb, u.off, st, enc σ) :: K, Rs) ∧
      VisitAt inProgram AL v₀ z Inv y (u.compL AL f) q vb st σ ∧ FL f (yseg y vb f) u.off st.1 st.2.1 st.2.2 σ := by
  obtain ⟨hs, hρ, hσ, hmv, hy⟩ := hu
  rw [hn] at hs hmv hy hfl
  have hI : isIslandC (.comp f g) = false := (Bool.or_eq_false_iff.mp hi).1
  have hO : occReadNode carries f g = false := (Bool.or_eq_false_iff.mp hi).2
  simp only [FlowIL, hI, hO, Bool.false_eq_true, ↓reduceIte] at hfl
  rw [yseg_comp_left, yseg_comp_right] at hfl
  refine ⟨?_, ⟨SubAt.compL hs, hρ, hσ, ?_, ?_⟩, hfl.1⟩
  · rw [hn]
    unfold wStepL
    rw [stepG_visit_comp (lay.tag_comp f g q vb hs) (by rw [lay.island_comp f g q vb hs]; exact hI)
      (by rw [lay.occ_comp f g q vb hs]; exact hO), lay.start_comp f g q vb hs]
    rfl
  · show (AL z).move st.2.1 (permLift (inProgram f) st.1) σ = u.σ z
    rw [← lay.inP_comp f g q vb hs]
    exact hmv
  · show yseg y vb f = (u.y z).take (nVars f)
    rw [← hy, yseg_comp_left]

/-- **The second arm of a composite off the island cores and the occurrences read at their outputs**: after the run of
the first arm and one step, its frame is on top, at the lift of the composite with the label and the twist `1`, on the
output of the first arm. -/
theorem visit_compR
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR v₀.node)
    (lv : WalkLeavesL code act inProgram outP ws (AL z) (HoutL z) T HL carries isIslandC enc Inv C C' y leafR leafO islandCol
      v₀.node)
    (ops : WalkOpsL act (AL z) (HoutL z) enc Inv lift tk dr mvS ct)
    (hact' : ∀ g, act 1 g = g)
    (hone : CompRelifts code act inProgram outP ws (AL z) (HoutL z) carries isIslandC Inv C C' lift)
    {u : RowVisit S H Z (fun z => (AL z).Sel) d} {q vb : ℕ} {st : LiftSt H R.Perms} {σ : (AL z).Sel}
    {f g : CExpr S} (hn : u.node = .comp f g) (hi : (isIslandC (.comp f g) || occReadNode carries f g) = false)
    (hu : VisitAt inProgram AL v₀ z Inv y u q vb st σ) (hfl : FL u.node (yseg y vb u.node) u.off st.1 st.2.1 st.2.2 σ)
    (K : List (WFrame (LiftSt H R.Perms) St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)) :
    ∃ (σ' : (AL z).Sel) (r : WRes (Fin M.blocks → T.Entry) St),
      WL^[1 + stepsF isIslandC carries f + 1] ((0, rootAt q u.node, vb, u.off, st, enc σ) :: K, Rs) =
          ((0, rootAt (q + f.tokens.length) g, vb + nVars f, u.off + nWord f, (st.1, 1, 1), enc σ') ::
            (2, rootAt q u.node, vb, u.off, st, enc σ) :: K, r :: Rs) ∧
        VisitAt inProgram AL v₀ z Inv y (u.compR code act inProgram outP ws AL HoutL f g) (q + f.tokens.length) (vb + nVars f)
          (st.1, 1, 1) σ' ∧
        FL g (yseg y (vb + nVars f) g) (u.off + nWord f) st.1 1 1 σ' := by
  obtain ⟨e1, ⟨hsf, -, -, -, -⟩, hflf⟩ := visit_compL lay hn hi hu hfl K Rs
  obtain ⟨hs, hρ, hσ, hmv, hy⟩ := hu
  rw [hn] at hs hmv hy hfl
  have hI : isIslandC (.comp f g) = false := (Bool.or_eq_false_iff.mp hi).1
  have hO : occReadNode carries f g = false := (Bool.or_eq_false_iff.mp hi).2
  have hrel := hone f g (yseg y vb (.comp f g)) u.off st.1 st.2.1 st.2.2 σ hσ hI hO hfl
  simp only [FlowIL, hI, hO, Bool.false_eq_true, ↓reduceIte] at hfl
  rw [yseg_comp_left, yseg_comp_right] at hfl
  rw [yseg_comp_left] at hrel
  have hrun := walk_fullL lay lv ops hone f q vb hsf u.off st σ ((1, rootAt q u.node, vb, u.off, st, enc σ) :: K) Rs
    hσ hflf
  refine ⟨outOL code act inProgram outP ws (AL z) (HoutL z) f (yseg y vb f) u.off st.1
      ((AL z).move st.2.1 (permLift (inProgram f) st.1) σ),
    resFL code act inProgram outP ws (AL z) (HoutL z) T HL carries isIslandC enc y f vb u.off st σ, ?_,
    ⟨SubAt.compR hs, hρ, inv_outOL (code := code) (inProgram := inProgram) (outP := outP) (ws := ws) ops f _ _ _ _
      (ops.inv_move _ _ _ hσ), ?_, ?_⟩, hfl.2⟩
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, e1, hrun]
    unfold wStepL
    rw [stepG_compMid, hn, lay.start_comp f g q vb hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
      lay.nV_comp f g q vb hs, ← rootAt_comp_g]
    rfl
  · show (AL z).move 1 (permLift (inProgram g) st.1) _ = outOL code act inProgram outP ws (AL z) (HoutL z) f
      ((u.y z).take (nVars f)) u.off u.ρ ((AL z).move 1 (permLift (inProgram f) u.ρ) (u.σ z))
    rw [← hmv, ← hy, yseg_comp_left, ← hρ, lay.inP_comp f g q vb hs, ops.move_move_lift, inv_mul_cancel, hact',
      one_mul]
    exact hrel
  · show yseg y (vb + nVars f) g = (u.y z).drop (nVars f)
    rw [← hy, yseg_comp_right]

/-- **The first arm of a tensor product**: one step of the walk puts its frame on top, at the left lift of the output of
the second arm, the label `top g · act t h` and the twist `t s`, on its part of the word of the tensor product. -/
theorem visit_tensorL
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR v₀.node)
    (ops : WalkOpsL act (AL z) (HoutL z) enc Inv lift tk dr mvS ct) (hact1 : ∀ t, act t 1 = 1)
    {u : RowVisit S H Z (fun z => (AL z).Sel) d} {q vb : ℕ} {st : LiftSt H R.Perms} {σ : (AL z).Sel}
    {f g : CExpr S} (hn : u.node = .tensor f g)
    (hu : VisitAt inProgram AL v₀ z Inv y u q vb st σ) (hfl : FL u.node (yseg y vb u.node) u.off st.1 st.2.1 st.2.2 σ)
    (K : List (WFrame (LiftSt H R.Perms) St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)) :
    WL ((0, rootAt q u.node, vb, u.off, st, enc σ) :: K, Rs) =
        ((0, rootAt q f, vb, u.off, liftTenL act inPT outPT topT (rootAt q u.node) st,
            enc ((AL z).take (inLen ws f) σ)) :: (3, rootAt q u.node, vb, u.off, st, enc σ) :: K, Rs) ∧
      VisitAt inProgram AL v₀ z Inv y (u.tensorL code act inProgram outP ws AL f g) q vb
        (liftTenL act inPT outPT topT (rootAt q u.node) st) ((AL z).take (inLen ws f) σ) ∧
      FL f (yseg y vb f) u.off (liftTenL act inPT outPT topT (rootAt q u.node) st).1
        (liftTenL act inPT outPT topT (rootAt q u.node) st).2.1 (liftTenL act inPT outPT topT (rootAt q u.node) st).2.2
        ((AL z).take (inLen ws f) σ) := by
  obtain ⟨hs, hρ, hσ, hmv, hy⟩ := hu
  rw [hn] at hs hmv hy hfl ⊢
  have hg := SubAt.tens_r hs
  simp only [FlowIL] at hfl
  rw [yseg_tensor_left, yseg_tensor_right] at hfl
  have hp : rootAt q (CExpr.tensor f g) - 1 = rootAt (q + f.tokens.length) g := (rootAt_tensor_g q f g).symm
  have hL : liftTenL act inPT outPT topT (rootAt q (CExpr.tensor f g)) st =
      (permLift (outP g) st.1,
        topCL code act inProgram outP g (yseg y (vb + nVars f) g) st.1 * act (permTwist (inProgram g) (outP g) st.1) st.2.1,
        permTwist (inProgram g) (outP g) st.1 * st.2.2) := by
    simp only [liftTenL]
    rw [lay.top_tensor f g q vb hs, hp, lay.inP_root g _ _ hg, lay.outP_root g _ _ hg]
  refine ⟨?_, ⟨SubAt.tens_l hs, ?_, ops.inv_take _ _ hσ, ?_, ?_⟩, ?_⟩
  · unfold wStepL
    rw [stepG_visit_tensor (lay.tag_tensor f g q vb hs), lay.start_tensor f g q vb hs,
      show q + f.tokens.length - 1 = rootAt q f from rfl, lay.iL_tensor f g q vb hs, ops.tk_enc σ _ hσ]
  · rw [hL]
    show permLift (outP g) st.1 = permLift (outP g) u.ρ
    rw [hρ]
  · rw [hL]
    show (AL z).move _ _ _ = (AL z).move (topCL code act inProgram outP g ((u.y z).drop (nVars f)) u.ρ *
      act (permTwist (inProgram g) (outP g) u.ρ) 1) (permLift (inProgram f) (permLift (outP g) u.ρ))
        ((AL z).take (inLen ws f) (u.σ z))
    rw [hact1, mul_one, ← hmv, ← hy, yseg_tensor_right, ← hρ, ops.take_move,
      ops.move_move_lift, lay.inP_tensor f g q vb hs, permLift_twist_tensor]
    rfl
  · show yseg y vb f = (u.y z).take (nVars f)
    rw [← hy, yseg_tensor_left]
  · rw [hL]
    exact hfl.2.1

/-- **The second arm of a tensor product**: after the run of the first arm and one step, its frame is on top, at the
state of the tensor product, on the rest of its word. -/
theorem visit_tensorR
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR v₀.node)
    (lv : WalkLeavesL code act inProgram outP ws (AL z) (HoutL z) T HL carries isIslandC enc Inv C C' y leafR leafO islandCol
      v₀.node)
    (ops : WalkOpsL act (AL z) (HoutL z) enc Inv lift tk dr mvS ct) (hact1 : ∀ t, act t 1 = 1)
    (hone : CompRelifts code act inProgram outP ws (AL z) (HoutL z) carries isIslandC Inv C C' lift)
    {u : RowVisit S H Z (fun z => (AL z).Sel) d} {q vb : ℕ} {st : LiftSt H R.Perms} {σ : (AL z).Sel}
    {f g : CExpr S} (hn : u.node = .tensor f g)
    (hu : VisitAt inProgram AL v₀ z Inv y u q vb st σ) (hfl : FL u.node (yseg y vb u.node) u.off st.1 st.2.1 st.2.2 σ)
    (K : List (WFrame (LiftSt H R.Perms) St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)) :
    ∃ r : WRes (Fin M.blocks → T.Entry) St,
      WL^[1 + stepsF isIslandC carries f + 1] ((0, rootAt q u.node, vb, u.off, st, enc σ) :: K, Rs) =
          ((0, rootAt (q + f.tokens.length) g, vb + nVars f, u.off + nWord f, st,
              enc ((AL z).drop (inLen ws f) σ)) :: (4, rootAt q u.node, vb, u.off, st, enc σ) :: K, r :: Rs) ∧
        VisitAt inProgram AL v₀ z Inv y (u.tensorR ws AL f g) (q + f.tokens.length) (vb + nVars f) st
          ((AL z).drop (inLen ws f) σ) ∧
        FL g (yseg y (vb + nVars f) g) (u.off + nWord f) st.1 st.2.1 st.2.2 ((AL z).drop (inLen ws f) σ) := by
  obtain ⟨e1, ⟨hsf, -, hσf, -, -⟩, hflf⟩ := visit_tensorL lay ops hact1 hn hu hfl K Rs
  obtain ⟨hs, hρ, hσ, hmv, hy⟩ := hu
  rw [hn] at hs hmv hy hfl
  simp only [FlowIL] at hfl
  rw [yseg_tensor_left, yseg_tensor_right] at hfl
  have hrun := walk_fullL lay lv ops hone f q vb hsf u.off _ _ ((3, rootAt q u.node, vb, u.off, st, enc σ) :: K) Rs hσf
    hflf
  refine ⟨resFL code act inProgram outP ws (AL z) (HoutL z) T HL carries isIslandC enc y f vb u.off
      (liftTenL act inPT outPT topT (rootAt q u.node) st) ((AL z).take (inLen ws f) σ), ?_,
    ⟨SubAt.tens_r hs, hρ, ops.inv_drop _ _ hσ, ?_, ?_⟩, hfl.2.2⟩
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, e1, hrun]
    unfold wStepL
    rw [stepG_tensMid, hn, lay.start_tensor f g q vb hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
      lay.nV_tensor f g q vb hs, lay.iL_tensor f g q vb hs, ← rootAt_tensor_g, ops.dr_enc σ _ hσ]
    rfl
  · show (AL z).move st.2.1 (permLift (inProgram g) st.1) _ = (AL z).drop (inLen ws f) (u.σ z)
    rw [← hmv, ops.drop_move, hfl.1, lay.inP_tensor f g q vb hs, permLift_drop_tensor]
  · show yseg y (vb + nVars f) g = (u.y z).drop (nVars f)
    rw [← hy, yseg_tensor_right]

/-- **The output-only walk of a subterm holds no frame of kind `0`**: along its run the stack is the stack below the
subterm with frames of the output-only walk on top. -/
theorem traceO_kinds
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR v₀.node)
    (lv : WalkLeavesL code act inProgram outP ws (AL z) (HoutL z) T HL carries isIslandC enc Inv C C' y leafR leafO islandCol
      v₀.node)
    (ops : WalkOpsL act (AL z) (HoutL z) enc Inv lift tk dr mvS ct) :
    ∀ (s : CExpr S) (q vb : ℕ), SubAt v₀.node 0 0 s q vb → ∀ (off : ℕ) (st : LiftSt H R.Perms) (τ : (AL z).Sel)
      (K : List (WFrame (LiftSt H R.Perms) St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)), Inv τ →
      FlowOutL code act inProgram outP ws (AL z) (HoutL z) C' s (yseg y vb s) off st.1 τ → ∀ k, k ≤ stepsO s →
      ∃ Kf Rf, WL^[k] ((5, rootAt q s, vb, off, st, enc τ) :: K, Rs) = (Kf ++ K, Rf ++ Rs) ∧
        ∀ fr ∈ Kf, fr.1 ≠ 0 := by
  intro s
  induction s
  case comp f g ihf ihg =>
    intro q vb hs off st τ K Rs hτ hfl k hk
    have hf := SubAt.compL hs
    have hg := SubAt.compR hs
    have hfl' : FlowOutL code act inProgram outP ws (AL z) (HoutL z) C' f (yseg y vb f) off st.1 τ ∧
        FlowOutL code act inProgram outP ws (AL z) (HoutL z) C' g (yseg y (vb + nVars f) g) (off + nWord f) st.1
          (outOL code act inProgram outP ws (AL z) (HoutL z) f (yseg y vb f) off st.1 τ) := by
      have := hfl
      simp only [FlowOutL] at this
      rwa [yseg_comp_left, yseg_comp_right] at this
    have hst : stepsO (CExpr.comp f g) = stepsO f + stepsO g + 3 := rfl
    have e1 : WL^[1] ((5, rootAt q (CExpr.comp f g), vb, off, st, enc τ) :: K, Rs) =
        ((5, rootAt q f, vb, off, st, enc τ) :: (6, rootAt q (CExpr.comp f g), vb, off, st, enc τ) :: K, Rs) := by
      rw [Function.iterate_one]
      unfold wStepL
      rw [stepG_visitO_comp (lay.tag_comp f g q vb hs), lay.start_comp f g q vb hs]
      rfl
    have e2 : WL^[1 + stepsO f + 1] ((5, rootAt q (CExpr.comp f g), vb, off, st, enc τ) :: K, Rs) =
        ((5, rootAt (q + f.tokens.length) g, vb + nVars f, off + nWord f, st,
            enc (outOL code act inProgram outP ws (AL z) (HoutL z) f (yseg y vb f) off st.1 τ)) ::
          (7, rootAt q (CExpr.comp f g), vb, off, st, enc τ) :: K,
          resOL code act inProgram outP ws (AL z) (HoutL z) T enc y f vb off st τ :: Rs) := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, e1, walk_outL lay lv ops f q vb hf off st τ _ Rs hτ
        hfl'.1, Function.iterate_one]
      unfold wStepL
      rw [stepG_compMidO, lay.start_comp f g q vb hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
        lay.nV_comp f g q vb hs, ← rootAt_comp_g]
      rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨[(5, rootAt q (CExpr.comp f g), vb, off, st, enc τ)], [], rfl, by simp⟩
    by_cases hkf : k ≤ 1 + stepsO f
    · obtain ⟨Kf, Rf, heq, hfr⟩ := ihf q vb hf off st τ _ Rs hτ hfl'.1 (k - 1) (by omega)
      refine ⟨Kf ++ [(6, rootAt q (CExpr.comp f g), vb, off, st, enc τ)], Rf, ?_, ?_⟩
      · rw [iterate_phase _ 1 k _ (by omega), e1, heq]
        simp
      · intro fr hfr'
        rcases List.mem_append.mp hfr' with hfr' | hfr'
        · exact hfr fr hfr'
        · simp only [List.mem_singleton] at hfr'
          subst hfr'
          simp
    by_cases hkg : k ≤ 1 + stepsO f + 1 + stepsO g
    · obtain ⟨Kf, Rf, heq, hfr⟩ := ihg (q + f.tokens.length) (vb + nVars f) hg (off + nWord f) st _ _ _
        (inv_outOL (code := code) (inProgram := inProgram) (outP := outP) (ws := ws) ops f _ _ _ _ hτ) hfl'.2
        (k - (1 + stepsO f + 1)) (by omega)
      refine ⟨Kf ++ [(7, rootAt q (CExpr.comp f g), vb, off, st, enc τ)],
        Rf ++ [resOL code act inProgram outP ws (AL z) (HoutL z) T enc y f vb off st τ], ?_, ?_⟩
      · rw [iterate_phase _ (1 + stepsO f + 1) k _ (by omega), e2, heq]
        simp
      · intro fr hfr'
        rcases List.mem_append.mp hfr' with hfr' | hfr'
        · exact hfr fr hfr'
        · simp only [List.mem_singleton] at hfr'
          subst hfr'
          simp
    · have hk' : k = stepsO (CExpr.comp f g) := by omega
      subst hk'
      exact ⟨[], [_], walk_outL lay lv ops (CExpr.comp f g) q vb hs off st τ K Rs hτ hfl, by simp⟩
  case tensor f g ihf ihg =>
    intro q vb hs off st τ K Rs hτ hfl k hk
    have hf := SubAt.tens_l hs
    have hg := SubAt.tens_r hs
    have hfl' : FlowOutL code act inProgram outP ws (AL z) (HoutL z) C' f (yseg y vb f) off (permLift (outP g) st.1)
          ((AL z).move (topCL code act inProgram outP g (yseg y (vb + nVars f) g) st.1)
            (permLift (inProgram f) (permLift (outP g) st.1)) ((AL z).take (inLen ws f) τ)) ∧
        FlowOutL code act inProgram outP ws (AL z) (HoutL z) C' g (yseg y (vb + nVars f) g) (off + nWord f) st.1
          ((AL z).drop (inLen ws f) τ) := by
      have := hfl
      simp only [FlowOutL] at this
      rwa [yseg_tensor_left, yseg_tensor_right] at this
    have hst : stepsO (CExpr.tensor f g) = stepsO f + stepsO g + 3 := rfl
    have hτ1 : Inv ((AL z).move (topCL code act inProgram outP g (yseg y (vb + nVars f) g) st.1)
        (permLift (inProgram f) (permLift (outP g) st.1)) ((AL z).take (inLen ws f) τ)) :=
      ops.inv_move _ _ _ (ops.inv_take _ _ hτ)
    have hp : rootAt q (CExpr.tensor f g) - 1 = rootAt (q + f.tokens.length) g := (rootAt_tensor_g q f g).symm
    have hO : liftTenO outPT (rootAt q (CExpr.tensor f g)) st = (permLift (outP g) st.1, st.2.1, st.2.2) := by
      simp only [liftTenO, hp, lay.outP_root g _ _ hg]
    have hM : liftMvO start inPT outPT topT mvS (rootAt q (CExpr.tensor f g)) st
          (tk (enc τ) (iL (start (rootAt q (CExpr.tensor f g) - 1) - 1))) =
        enc ((AL z).move (topCL code act inProgram outP g (yseg y (vb + nVars f) g) st.1)
          (permLift (inProgram f) (permLift (outP g) st.1)) ((AL z).take (inLen ws f) τ)) := by
      simp only [liftMvO]
      rw [lay.top_tensor f g q vb hs, lay.start_tensor f g q vb hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
        lay.iL_tensor f g q vb hs, lay.inP_root f _ _ hf, hp, lay.outP_root g _ _ hg, ops.tk_enc τ _ hτ,
        ops.mv_enc _ _ _ (ops.inv_take _ _ hτ)]
    have e1 : WL^[1] ((5, rootAt q (CExpr.tensor f g), vb, off, st, enc τ) :: K, Rs) =
        ((5, rootAt q f, vb, off, (permLift (outP g) st.1, st.2.1, st.2.2),
            enc ((AL z).move (topCL code act inProgram outP g (yseg y (vb + nVars f) g) st.1)
              (permLift (inProgram f) (permLift (outP g) st.1)) ((AL z).take (inLen ws f) τ))) ::
          (8, rootAt q (CExpr.tensor f g), vb, off, st, enc τ) :: K, Rs) := by
      rw [Function.iterate_one]
      unfold wStepL
      rw [stepG_visitO_tensor (lay.tag_tensor f g q vb hs), hO, hM, lay.start_tensor f g q vb hs]
      rfl
    have e2 : WL^[1 + stepsO f + 1] ((5, rootAt q (CExpr.tensor f g), vb, off, st, enc τ) :: K, Rs) =
        ((5, rootAt (q + f.tokens.length) g, vb + nVars f, off + nWord f, st, enc ((AL z).drop (inLen ws f) τ)) ::
          (9, rootAt q (CExpr.tensor f g), vb, off, st, enc τ) :: K,
          resOL code act inProgram outP ws (AL z) (HoutL z) T enc y f vb off (permLift (outP g) st.1, st.2.1, st.2.2)
            ((AL z).move (topCL code act inProgram outP g (yseg y (vb + nVars f) g) st.1)
              (permLift (inProgram f) (permLift (outP g) st.1)) ((AL z).take (inLen ws f) τ)) :: Rs) := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, e1, walk_outL lay lv ops f q vb hf off _ _ _ Rs hτ1
        hfl'.1, Function.iterate_one]
      unfold wStepL
      rw [stepG_tensMidO, lay.start_tensor f g q vb hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
        lay.nV_tensor f g q vb hs, lay.iL_tensor f g q vb hs, ← rootAt_tensor_g, ops.dr_enc τ _ hτ]
      rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨[(5, rootAt q (CExpr.tensor f g), vb, off, st, enc τ)], [], rfl, by simp⟩
    by_cases hkf : k ≤ 1 + stepsO f
    · obtain ⟨Kf, Rf, heq, hfr⟩ := ihf q vb hf off (permLift (outP g) st.1, st.2.1, st.2.2) _ _ Rs hτ1 hfl'.1 (k - 1)
        (by omega)
      refine ⟨Kf ++ [(8, rootAt q (CExpr.tensor f g), vb, off, st, enc τ)], Rf, ?_, ?_⟩
      · rw [iterate_phase _ 1 k _ (by omega), e1, heq]
        simp
      · intro fr hfr'
        rcases List.mem_append.mp hfr' with hfr' | hfr'
        · exact hfr fr hfr'
        · simp only [List.mem_singleton] at hfr'
          subst hfr'
          simp
    by_cases hkg : k ≤ 1 + stepsO f + 1 + stepsO g
    · obtain ⟨Kf, Rf, heq, hfr⟩ := ihg (q + f.tokens.length) (vb + nVars f) hg (off + nWord f) st _ _ _
        (ops.inv_drop _ _ hτ) hfl'.2 (k - (1 + stepsO f + 1)) (by omega)
      refine ⟨Kf ++ [(9, rootAt q (CExpr.tensor f g), vb, off, st, enc τ)],
        Rf ++ [resOL code act inProgram outP ws (AL z) (HoutL z) T enc y f vb off (permLift (outP g) st.1, st.2.1, st.2.2)
            ((AL z).move (topCL code act inProgram outP g (yseg y (vb + nVars f) g) st.1)
              (permLift (inProgram f) (permLift (outP g) st.1)) ((AL z).take (inLen ws f) τ))], ?_, ?_⟩
      · rw [iterate_phase _ (1 + stepsO f + 1) k _ (by omega), e2, heq]
        simp
      · intro fr hfr'
        rcases List.mem_append.mp hfr' with hfr' | hfr'
        · exact hfr fr hfr'
        · simp only [List.mem_singleton] at hfr'
          subst hfr'
          simp
    · have hk' : k = stepsO (CExpr.tensor f g) := by omega
      subst hk'
      exact ⟨[], [_], walk_outL lay lv ops (CExpr.tensor f g) q vb hs off st τ K Rs hτ hfl, by simp⟩
  all_goals
    intro q vb hs off st τ K Rs hτ hfl k hk
    have e := walk_outL lay lv ops _ q vb hs off st τ K Rs hτ hfl
    simp only [stepsO, Function.iterate_one] at e hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact ⟨[(5, rootAt q _, vb, off, st, enc τ)], [], rfl, by simp⟩
    · exact ⟨[], [_], by rw [Function.iterate_one, e]; rfl, by simp⟩

/-- **Along the run of the walk of a node every frame of kind `0` is the frame of a node reached from the root with
its flow condition**: the
stack is the stack below the node with such frames and the frames of the steps of the composites, the tensor products
and the output-only walks of the island cores on top. -/
theorem trace_visits_fl
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR v₀.node)
    (lv : WalkLeavesL code act inProgram outP ws (AL z) (HoutL z) T HL carries isIslandC enc Inv C C' y leafR leafO islandCol
      v₀.node)
    (ops : WalkOpsL act (AL z) (HoutL z) enc Inv lift tk dr mvS ct) (hact1 : ∀ t, act t 1 = 1)
    (hact' : ∀ g, act 1 g = g)
    (hone : CompRelifts code act inProgram outP ws (AL z) (HoutL z) carries isIslandC Inv C C' lift) :
    ∀ (s : CExpr S) (u : RowVisit S H Z (fun z => (AL z).Sel) d) (q vb : ℕ) (st : LiftSt H R.Perms)
      (σ : (AL z).Sel) (K : List (WFrame (LiftSt H R.Perms) St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)),
      u.node = s → RowVisitsAt code act inProgram outP ws AL HoutL carries isIslandC v₀ u q →
      VisitAt inProgram AL v₀ z Inv y u q vb st σ → FL s (yseg y vb s) u.off st.1 st.2.1 st.2.2 σ →
      ∀ k, k ≤ stepsF isIslandC carries s →
        ∃ Kf Rf, WL^[k] ((0, rootAt q s, vb, u.off, st, enc σ) :: K, Rs) = (Kf ++ K, Rf ++ Rs) ∧
          ∀ fr ∈ Kf, fr.1 = 0 →
            NodeFrameFL code act inProgram outP ws AL HoutL carries isIslandC v₀ z Inv y enc C C' lift fr := by
  intro s
  induction s
  case comp f g ihf ihg =>
    intro u q vb st σ K Rs hn hu hv hfl k hk
    have hs := hv.1
    rw [hn] at hs
    have hσ := hv.2.2.1
    have hself : NodeFrameFL code act inProgram outP ws AL HoutL carries isIslandC v₀ z Inv y enc C C' lift
        (0, rootAt q (CExpr.comp f g), vb, u.off, st, enc σ) :=
      ⟨u, q, hu, vb, st, σ, by rw [hn], hv, by rw [hn]; exact hfl⟩
    have hfull := walk_fullL lay lv ops hone (CExpr.comp f g) q vb hs u.off st σ K Rs hσ hfl
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨[(0, rootAt q (CExpr.comp f g), vb, u.off, st, enc σ)], [], rfl, fun fr hfr _ => ?_⟩
      simp only [List.mem_singleton] at hfr
      subst hfr
      exact hself
    by_cases hI : isIslandC (CExpr.comp f g) = true
    · have hflO : FlowOutL code act inProgram outP ws (AL z) (HoutL z) C' (CExpr.comp f g) (yseg y vb (CExpr.comp f g)) u.off
          st.1 ((AL z).move st.2.1 (permLift (inProgram (CExpr.comp f g)) st.1) σ) := by
        have := hfl
        simp only [FlowIL, hI, ↓reduceIte] at this
        exact this
      have hst : stepsF isIslandC carries (CExpr.comp f g) = 1 + stepsO (CExpr.comp f g) + 1 := by
        simp only [stepsF, hI, ↓reduceIte]
        omega
      have hM : liftMvI inPT mvS (rootAt q (CExpr.comp f g)) st (enc σ) =
          enc ((AL z).move st.2.1 (permLift (inProgram (CExpr.comp f g)) st.1) σ) := by
        rw [liftMvI, lay.inP_root _ q vb hs, ops.mv_enc _ _ _ hσ]
      have e1 : WL^[1] ((0, rootAt q (CExpr.comp f g), vb, u.off, st, enc σ) :: K, Rs) =
          ((5, rootAt q (CExpr.comp f g), vb, u.off, liftCompR (rootAt q (CExpr.comp f g)) st,
              enc ((AL z).move st.2.1 (permLift (inProgram (CExpr.comp f g)) st.1) σ)) ::
            (10, rootAt q (CExpr.comp f g), vb, u.off, st, enc σ) :: K, Rs) := by
        rw [Function.iterate_one]
        unfold wStepL
        rw [stepG_visit_island (lay.tag_comp f g q vb hs) (by rw [lay.island_comp f g q vb hs]; exact hI), hM]
      by_cases hkO : k ≤ 1 + stepsO (CExpr.comp f g)
      · obtain ⟨Kf, Rf, heq, hfr⟩ := traceO_kinds lay lv ops (CExpr.comp f g) q vb hs u.off
          (liftCompR (rootAt q (CExpr.comp f g)) st) _ ((10, rootAt q (CExpr.comp f g), vb, u.off, st, enc σ) :: K) Rs
          (ops.inv_move _ _ _ hσ) hflO (k - 1) (by omega)
        refine ⟨Kf ++ [(10, rootAt q (CExpr.comp f g), vb, u.off, st, enc σ)], Rf, ?_, ?_⟩
        · rw [iterate_phase _ 1 k _ (by omega), e1, heq]
          simp
        · intro fr hfr' h0
          rcases List.mem_append.mp hfr' with hfr' | hfr'
          · exact absurd h0 (hfr fr hfr')
          · simp only [List.mem_singleton] at hfr'
            subst hfr'
            simp at h0
      · have hk' : k = stepsF isIslandC carries (CExpr.comp f g) := by omega
        subst hk'
        exact ⟨[], [_], hfull, by simp⟩
    · have hI' : isIslandC (CExpr.comp f g) = false := by simpa using hI
      by_cases hO : occReadNode carries f g = true
      · have hst : stepsF isIslandC carries (CExpr.comp f g) = 1 := by simp [stepsF, hI', hO]
        have hk' : k = stepsF isIslandC carries (CExpr.comp f g) := by omega
        subst hk'
        exact ⟨[], [_], hfull, by simp⟩
      · have hO' : occReadNode carries f g = false := by simpa using hO
        have hi : (isIslandC (CExpr.comp f g) || occReadNode carries f g) = false := by simp [hI', hO']
        have hst : stepsF isIslandC carries (CExpr.comp f g) =
            stepsF isIslandC carries f + stepsF isIslandC carries g + 3 := by
          simp only [stepsF, hI', hO', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨e1, hvf, hflf⟩ := visit_compL lay hn hi hv (by rw [hn]; exact hfl) K Rs
        rw [hn] at e1
        obtain ⟨σ', r, e2, hvg, hflg⟩ := visit_compR lay lv ops hact' hone hn hi hv (by rw [hn]; exact hfl) K Rs
        rw [hn] at e2
        by_cases hkf : k ≤ 1 + stepsF isIslandC carries f
        · obtain ⟨Kf, Rf, heq, hfr⟩ := ihf (u.compL AL f) q vb st σ
            ((1, rootAt q (CExpr.comp f g), vb, u.off, st, enc σ) :: K) Rs rfl (RowVisitsAt.compL hu hn hi) hvf hflf
            (k - 1) (by omega)
          refine ⟨Kf ++ [(1, rootAt q (CExpr.comp f g), vb, u.off, st, enc σ)], Rf, ?_, ?_⟩
          · rw [iterate_phase _ 1 k _ (by omega), Function.iterate_one, e1]
            refine heq.trans ?_
            simp
          · intro fr hfr' h0
            rcases List.mem_append.mp hfr' with hfr' | hfr'
            · exact hfr fr hfr' h0
            · simp only [List.mem_singleton] at hfr'
              subst hfr'
              simp at h0
        by_cases hkg : k ≤ 1 + stepsF isIslandC carries f + 1 + stepsF isIslandC carries g
        · obtain ⟨Kf, Rf, heq, hfr⟩ := ihg (u.compR code act inProgram outP ws AL HoutL f g) (q + f.tokens.length)
            (vb + nVars f) (st.1, 1, 1) σ' ((2, rootAt q (CExpr.comp f g), vb, u.off, st, enc σ) :: K) (r :: Rs) rfl
            (RowVisitsAt.compR hu hn hi) hvg hflg (k - (1 + stepsF isIslandC carries f + 1)) (by omega)
          refine ⟨Kf ++ [(2, rootAt q (CExpr.comp f g), vb, u.off, st, enc σ)], Rf ++ [r], ?_, ?_⟩
          · rw [iterate_phase _ (1 + stepsF isIslandC carries f + 1) k _ (by omega), e2]
            refine heq.trans ?_
            simp
          · intro fr hfr' h0
            rcases List.mem_append.mp hfr' with hfr' | hfr'
            · exact hfr fr hfr' h0
            · simp only [List.mem_singleton] at hfr'
              subst hfr'
              simp at h0
        · have hk' : k = stepsF isIslandC carries (CExpr.comp f g) := by omega
          subst hk'
          exact ⟨[], [_], hfull, by simp⟩
  case tensor f g ihf ihg =>
    intro u q vb st σ K Rs hn hu hv hfl k hk
    have hs := hv.1
    rw [hn] at hs
    have hσ := hv.2.2.1
    have hself : NodeFrameFL code act inProgram outP ws AL HoutL carries isIslandC v₀ z Inv y enc C C' lift
        (0, rootAt q (CExpr.tensor f g), vb, u.off, st, enc σ) :=
      ⟨u, q, hu, vb, st, σ, by rw [hn], hv, by rw [hn]; exact hfl⟩
    have hfull := walk_fullL lay lv ops hone (CExpr.tensor f g) q vb hs u.off st σ K Rs hσ hfl
    have hst : stepsF isIslandC carries (CExpr.tensor f g) =
        stepsF isIslandC carries f + stepsF isIslandC carries g + 3 := rfl
    obtain ⟨e1, hvf, hflf⟩ := visit_tensorL lay ops hact1 hn hv (by rw [hn]; exact hfl) K Rs
    rw [hn] at e1 hvf hflf
    obtain ⟨r, e2, hvg, hflg⟩ := visit_tensorR lay lv ops hact1 hone hn hv (by rw [hn]; exact hfl) K Rs
    rw [hn] at e2
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨[(0, rootAt q (CExpr.tensor f g), vb, u.off, st, enc σ)], [], rfl, fun fr hfr _ => ?_⟩
      simp only [List.mem_singleton] at hfr
      subst hfr
      exact hself
    by_cases hkf : k ≤ 1 + stepsF isIslandC carries f
    · obtain ⟨Kf, Rf, heq, hfr⟩ := ihf (u.tensorL code act inProgram outP ws AL f g) q vb _ _
        ((3, rootAt q (CExpr.tensor f g), vb, u.off, st, enc σ) :: K) Rs rfl (RowVisitsAt.tensorL hu hn) hvf hflf
        (k - 1) (by omega)
      refine ⟨Kf ++ [(3, rootAt q (CExpr.tensor f g), vb, u.off, st, enc σ)], Rf, ?_, ?_⟩
      · rw [iterate_phase _ 1 k _ (by omega), Function.iterate_one, e1]
        refine heq.trans ?_
        simp
      · intro fr hfr' h0
        rcases List.mem_append.mp hfr' with hfr' | hfr'
        · exact hfr fr hfr' h0
        · simp only [List.mem_singleton] at hfr'
          subst hfr'
          simp at h0
    by_cases hkg : k ≤ 1 + stepsF isIslandC carries f + 1 + stepsF isIslandC carries g
    · obtain ⟨Kf, Rf, heq, hfr⟩ := ihg (u.tensorR ws AL f g) (q + f.tokens.length) (vb + nVars f) st _
        ((4, rootAt q (CExpr.tensor f g), vb, u.off, st, enc σ) :: K) (r :: Rs) rfl (RowVisitsAt.tensorR hu hn) hvg
        hflg (k - (1 + stepsF isIslandC carries f + 1)) (by omega)
      refine ⟨Kf ++ [(4, rootAt q (CExpr.tensor f g), vb, u.off, st, enc σ)], Rf ++ [r], ?_, ?_⟩
      · rw [iterate_phase _ (1 + stepsF isIslandC carries f + 1) k _ (by omega), e2]
        refine heq.trans ?_
        simp
      · intro fr hfr' h0
        rcases List.mem_append.mp hfr' with hfr' | hfr'
        · exact hfr fr hfr' h0
        · simp only [List.mem_singleton] at hfr'
          subst hfr'
          simp at h0
    · have hk' : k = stepsF isIslandC carries (CExpr.tensor f g) := by omega
      subst hk'
      exact ⟨[], [_], hfull, by simp⟩
  all_goals
    intro u q vb st σ K Rs hn hu hv hfl k hk
    have hs := hv.1
    rw [hn] at hs
    have e := walk_fullL lay lv ops hone _ q vb hs u.off st σ K Rs hv.2.2.1 hfl
    simp only [stepsF, Function.iterate_one] at e hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · refine ⟨[(0, rootAt q _, vb, u.off, st, enc σ)], [], rfl, fun fr hfr _ => ?_⟩
      simp only [List.mem_singleton] at hfr
      subst hfr
      exact ⟨u, q, hu, vb, st, σ, by rw [hn], hv, by rw [hn]; exact hfl⟩
    · exact ⟨[], [_], by rw [Function.iterate_one, e]; rfl, by simp⟩

/-- **Along the run of the walk of a node every frame of kind `0` is the frame of a node reached from the root**: the
stack is the stack below the node with such frames and the frames of the steps of the composites, the tensor products
and the output-only walks of the island cores on top. -/
theorem trace_visits
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR v₀.node)
    (lv : WalkLeavesL code act inProgram outP ws (AL z) (HoutL z) T HL carries isIslandC enc Inv C C' y leafR leafO islandCol
      v₀.node)
    (ops : WalkOpsL act (AL z) (HoutL z) enc Inv lift tk dr mvS ct) (hact1 : ∀ t, act t 1 = 1)
    (hact' : ∀ g, act 1 g = g)
    (hone : CompRelifts code act inProgram outP ws (AL z) (HoutL z) carries isIslandC Inv C C' lift) :
    ∀ (s : CExpr S) (u : RowVisit S H Z (fun z => (AL z).Sel) d) (q vb : ℕ) (st : LiftSt H R.Perms)
      (σ : (AL z).Sel) (K : List (WFrame (LiftSt H R.Perms) St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)),
      u.node = s → RowVisitsAt code act inProgram outP ws AL HoutL carries isIslandC v₀ u q →
      VisitAt inProgram AL v₀ z Inv y u q vb st σ → FL s (yseg y vb s) u.off st.1 st.2.1 st.2.2 σ →
      ∀ k, k ≤ stepsF isIslandC carries s →
        ∃ Kf Rf, WL^[k] ((0, rootAt q s, vb, u.off, st, enc σ) :: K, Rs) = (Kf ++ K, Rf ++ Rs) ∧
          ∀ fr ∈ Kf, fr.1 = 0 → NodeFrame code act inProgram outP ws AL HoutL carries isIslandC v₀ z Inv y enc fr := by
  intro s u q vb st σ K Rs hn hu hv hfl k hk
  obtain ⟨Kf, Rf, heq, hgood⟩ := trace_visits_fl lay lv ops hact1 hact' hone s u q vb st σ K Rs hn hu hv hfl k hk
  refine ⟨Kf, Rf, heq, fun fr hfr h0 => ?_⟩
  obtain ⟨v, q', hv', vb', st', σ', e, hvis, -⟩ := hgood fr hfr h0
  exact ⟨v, q', hv', vb', st', σ', e, hvis⟩

/-- **Every node reached from the root is on top of the walk at the lifts** after some steps from the frame of the
root, with the steps of its own run still within those of the root, its frame holding the node with its flow
conditions. -/
theorem visit_reached
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR v₀.node)
    (lv : WalkLeavesL code act inProgram outP ws (AL z) (HoutL z) T HL carries isIslandC enc Inv C C' y leafR leafO islandCol
      v₀.node)
    (ops : WalkOpsL act (AL z) (HoutL z) enc Inv lift tk dr mvS ct) (hact1 : ∀ t, act t 1 = 1)
    (hact' : ∀ g, act 1 g = g)
    (hone : CompRelifts code act inProgram outP ws (AL z) (HoutL z) carries isIslandC Inv C C' lift)
    {st₀ : LiftSt H R.Perms} {σ₀ : (AL z).Sel} (h₀ : VisitAt inProgram AL v₀ z Inv y v₀ 0 0 st₀ σ₀)
    (hfl₀ : FL v₀.node (yseg y 0 v₀.node) v₀.off st₀.1 st₀.2.1 st₀.2.2 σ₀)
    {v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries isIslandC v₀ v q) :
    ∃ (k : ℕ) (K : List (WFrame (LiftSt H R.Perms) St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)) (vb : ℕ)
      (st : LiftSt H R.Perms) (σ : (AL z).Sel),
      WL^[k] ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], []) =
          ((0, rootAt q v.node, vb, v.off, st, enc σ) :: K, Rs) ∧
        k + stepsF isIslandC carries v.node ≤ stepsF isIslandC carries v₀.node ∧
        VisitAt inProgram AL v₀ z Inv y v q vb st σ ∧ FL v.node (yseg y vb v.node) v.off st.1 st.2.1 st.2.2 σ := by
  induction hv with
  | root => exact ⟨0, [], [], 0, st₀, σ₀, rfl, by omega, h₀, hfl₀⟩
  | @compL u f g q _ hn hi ih =>
      obtain ⟨k, K, Rs, vb, st, σ, he, hk, hu, hfl⟩ := ih
      obtain ⟨e1, hv', hfl'⟩ := visit_compL lay hn hi hu hfl K Rs
      have hI : isIslandC (.comp f g) = false := (Bool.or_eq_false_iff.mp hi).1
      have hO : occReadNode carries f g = false := (Bool.or_eq_false_iff.mp hi).2
      have hst : stepsF isIslandC carries u.node = stepsF isIslandC carries f + stepsF isIslandC carries g + 3 := by
        rw [hn]
        simp only [stepsF, hI, hO, Bool.false_eq_true, ↓reduceIte]
      refine ⟨1 + k, (1, rootAt q u.node, vb, u.off, st, enc σ) :: K, Rs, vb, st, σ, ?_, ?_, hv', hfl'⟩
      · show WL^[1 + k] _ =
          ((0, rootAt q f, vb, u.off, st, enc σ) :: (1, rootAt q u.node, vb, u.off, st, enc σ) :: K, Rs)
        rw [Function.iterate_add_apply, he, Function.iterate_one, e1]
      · show 1 + k + stepsF isIslandC carries f ≤ _
        omega
  | @compR u f g q _ hn hi ih =>
      obtain ⟨k, K, Rs, vb, st, σ, he, hk, hu, hfl⟩ := ih
      obtain ⟨σ', r, e2, hv', hfl'⟩ := visit_compR lay lv ops hact' hone hn hi hu hfl K Rs
      have hI : isIslandC (.comp f g) = false := (Bool.or_eq_false_iff.mp hi).1
      have hO : occReadNode carries f g = false := (Bool.or_eq_false_iff.mp hi).2
      have hst : stepsF isIslandC carries u.node = stepsF isIslandC carries f + stepsF isIslandC carries g + 3 := by
        rw [hn]
        simp only [stepsF, hI, hO, Bool.false_eq_true, ↓reduceIte]
      refine ⟨1 + stepsF isIslandC carries f + 1 + k, (2, rootAt q u.node, vb, u.off, st, enc σ) :: K, r :: Rs,
        vb + nVars f, (st.1, 1, 1), σ', ?_, ?_, hv', hfl'⟩
      · show WL^[1 + stepsF isIslandC carries f + 1 + k] _ = ((0, rootAt (q + f.tokens.length) g, vb + nVars f,
          u.off + nWord f, (st.1, 1, 1), enc σ') :: (2, rootAt q u.node, vb, u.off, st, enc σ) :: K, r :: Rs)
        rw [Function.iterate_add_apply, he, e2]
      · show 1 + stepsF isIslandC carries f + 1 + k + stepsF isIslandC carries g ≤ _
        omega
  | @tensorL u f g q _ hn ih =>
      obtain ⟨k, K, Rs, vb, st, σ, he, hk, hu, hfl⟩ := ih
      obtain ⟨e1, hv', hfl'⟩ := visit_tensorL lay ops hact1 hn hu hfl K Rs
      have hst : stepsF isIslandC carries u.node = stepsF isIslandC carries f + stepsF isIslandC carries g + 3 := by
        rw [hn]
        rfl
      refine ⟨1 + k, (3, rootAt q u.node, vb, u.off, st, enc σ) :: K, Rs, vb,
        liftTenL act inPT outPT topT (rootAt q u.node) st, (AL z).take (inLen ws f) σ, ?_, ?_, hv', hfl'⟩
      · show WL^[1 + k] _ = ((0, rootAt q f, vb, u.off, liftTenL act inPT outPT topT (rootAt q u.node) st,
          enc ((AL z).take (inLen ws f) σ)) :: (3, rootAt q u.node, vb, u.off, st, enc σ) :: K, Rs)
        rw [Function.iterate_add_apply, he, Function.iterate_one, e1]
      · show 1 + k + stepsF isIslandC carries f ≤ _
        omega
  | @tensorR u f g q _ hn ih =>
      obtain ⟨k, K, Rs, vb, st, σ, he, hk, hu, hfl⟩ := ih
      obtain ⟨r, e2, hv', hfl'⟩ := visit_tensorR lay lv ops hact1 hone hn hu hfl K Rs
      have hst : stepsF isIslandC carries u.node = stepsF isIslandC carries f + stepsF isIslandC carries g + 3 := by
        rw [hn]
        rfl
      refine ⟨1 + stepsF isIslandC carries f + 1 + k, (4, rootAt q u.node, vb, u.off, st, enc σ) :: K, r :: Rs,
        vb + nVars f, st, (AL z).drop (inLen ws f) σ, ?_, ?_, hv', hfl'⟩
      · show WL^[1 + stepsF isIslandC carries f + 1 + k] _ = ((0, rootAt (q + f.tokens.length) g, vb + nVars f,
          u.off + nWord f, st, enc ((AL z).drop (inLen ws f) σ)) :: (4, rootAt q u.node, vb, u.off, st, enc σ) :: K,
          r :: Rs)
        rw [Function.iterate_add_apply, he, e2]
      · show 1 + stepsF isIslandC carries f + 1 + k + stepsF isIslandC carries g ≤ _
        omega

omit [Group H] in
/-- The run of the walk of a subterm takes a step at least. -/
theorem stepsF_pos : ∀ s : CExpr S, 0 < stepsF isIslandC carries s
  | .comp f g => by
      simp only [stepsF]
      split_ifs <;> omega
  | .tensor f g => by
      simp only [stepsF]
      omega
  | .occ _ | .read _ | .table _ _ _ | .identity _ | .cup _ | .cap _ | .select _ => Nat.one_pos

/-- **The input selection of a node from its frame**: the word of the frame moved by the label of its state at the left
lift of the input of the node. -/
theorem VisitAt.input
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR v₀.node)
    (ops : WalkOpsL act (AL z) (HoutL z) enc Inv lift tk dr mvS ct)
    {v : RowVisit S H Z (fun z => (AL z).Sel) d} {q vb : ℕ} {st : LiftSt H R.Perms} {σ : (AL z).Sel}
    (hv : VisitAt inProgram AL v₀ z Inv y v q vb st σ) :
    liftMvI inPT mvS (rootAt q v.node) st (enc σ) = enc (v.σ z) := by
  obtain ⟨hs, -, hσ, hmv, -⟩ := hv
  rw [liftMvI, lay.inP_root _ q vb hs, ops.mv_enc _ _ _ hσ, hmv]

end Frames

/-! ## The walk fold at the lifts on any fuel -/

section Fold

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] {readers : Fin n → ℕ}
  {d : ℕ} {code : R.Perms ↪ Fin d} {inProgram outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv} {HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel}
  {carries : Fin S.coupons → Bool} {isIslandC : CExpr S → Bool} {Inv Q : AL.Sel → Prop} {sz : AL.Sel → ℕ}
  {Kn : ℕ} {C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop}
  {C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop} {lift : Fin n → H} {y : List (Fin d)} {c : CExpr S}
  {St : Type} [Inhabited St] (eSt : BitEncoding St) (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry} {enc : AL.Sel → St}
  {tB : ℕ} {E : Type} (eE : BitEncoding E) (act : H → R.Perms → R.Perms)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)
  (leafRP leafOP : Program (E × WFrame (LiftSt H R.Perms) St) (WRes (Fin M.blocks → T.Entry) St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBits eSt T LB))
  (islandColP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) (colBits T LB))
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt) (env : E)

/-- **The walk fold at the lifts at the cap of the walk iterates the walk on any fuel**: at a cap `Cw (A + 1)^ew` where
`Cw (N + 1)^ew` bounds `walkCap N` and `N ≤ A (n + 1)` bounds the sizes at the environment with the initial state of
size `n`, the fold from the frame of the root iterates the step of the walk at the lifts as often as the fuel is
long. -/
theorem walkFoldPL_run_walk
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y (fun p => tagP.run (env, p))
      (fun p => startP.run (env, p)) (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p))
      (fun p => inPP.run (env, p)) (fun p => outPP.run (env, p)) (fun p ρ => topP.run (env, (p, ρ)))
      (fun p => islP.run (env, p)) (fun p => occP.run (env, p)) c)
    (lv : WalkLeavesL code act inProgram outP ws AL HoutL T HL carries isIslandC enc Inv C C' y
      (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (env, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) c)
    (ops : WalkOpsL act AL HoutL enc Inv lift (fun σ n => tkP.run (env, (σ, n))) (fun σ n => drP.run (env, (σ, n)))
      (fun g l τ => mvSP.run (env, (g, (l, τ)))) (fun a b => ctProgram.run (a, b)))
    (hone : CompRelifts code act inProgram outP ws AL HoutL carries isIslandC Inv C C' lift)
    (so : TraceOpsL code act inProgram outP ws AL HoutL carries isIslandC Inv Q sz Kn C C' lift y c)
    (hSt : ∀ σ, Q σ → eSt.size (enc σ) ≤ 2 * (sz σ * (tB + 1) + 1)) (CL eL : ℕ)
    (hL : ∀ x, (wgRsBits eSt T LB).size (leafRP.run x) ≤
      CL * ((prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)).size x + 1) ^ eL)
    (CI eI : ℕ)
    (hI : ∀ x, (colBits T LB).size (islandColP.run x) ≤
      CI * ((prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)).size x + 1) ^ eI)
    (σ₀ : AL.Sel) (st₀ : LiftSt H R.Perms) (hσ₀ : Inv σ₀) (hq₀ : Q σ₀)
    (hfl : FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift c (yseg y 0 c) 0 st₀.1 st₀.2.1 st₀.2.2 σ₀)
    (reset : E × WgSt (LiftSt H R.Perms) St T) (tokF : ℕ → ℕ) (Cw ew : ℕ)
    (hcap : ∀ N, walkCap T LB (liftStSize R H) tokF CL eL CI eI N ≤ Cw * (N + 1) ^ ew) (A N : ℕ)
    (hN : N ≤ A * ((prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB)).size
      (env, ([(0, rootAt 0 c, 0, 0, st₀, enc σ₀)], [])) + 1))
    (hE : eE.size env ≤ N) (hc : c.tokens.length ≤ N) (hv : nVars c ≤ N)
    (hB : sz σ₀ + Kn * c.tokens.length ≤ wcB N) (htB : tB ≤ tokF N) (us : List Unit) :
    (walkFoldPL eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
        ctProgram reset (Cw * (A + 1) ^ ew) ew).run ((env, ([(0, rootAt 0 c, 0, 0, st₀, enc σ₀)], [])), us) =
      (env, (wStepLE eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
        drP ctProgram env)^[us.length] ([(0, rootAt 0 c, 0, 0, st₀, enc σ₀)], [])) := by
  refine walkFoldPL_run eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
    drP ctProgram reset _ _ env _ us fun k _ => ?_
  rw [wStepLE_eq]
  have hm := size_fst_le (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB)) (listBitEncoding unitBitEncoding)
    ((env, ([(0, rootAt 0 c, 0, 0, st₀, enc σ₀)], [])), us)
  exact le_trans (walk_state_le_capL eSt T LB eE act leafRP islandColP env lay lv ops hone so hSt CL eL hL CI eI hI σ₀
    st₀ hσ₀ hq₀ hfl tokF N hE hc hv hB htB k)
    (le_trans (hcap N) (cap_le_input (hN.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hm)))))

end Fold

/-! ## The frame of the node at a token as a program -/

section Programs

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run findProgram findProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] {readers : Fin n → ℕ}
  {St : Type} [Inhabited St] (eSt : BitEncoding St) (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  {E : Type} (eE : BitEncoding E) (act : H → R.Perms → R.Perms)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)
  (leafRP leafOP : Program (E × WFrame (LiftSt H R.Perms) St) (WRes (Fin M.blocks → T.Entry) St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBits eSt T LB))
  (islandColP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) (colBits T LB))
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt) (reset : E × WgSt (LiftSt H R.Perms) St T) (Cf ef : ℕ)

/-- The walk fold at the lifts with all its data. -/
local notation "WFP" => walkFoldPL eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP
  islandColP tkP drP ctProgram reset Cf ef

/-- The encoding of the input of the search: the environment with the initial state, the fuel and a token. -/
local notation "XI" => prodBitEncoding (prodBitEncoding (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB))
  (listBitEncoding unitBitEncoding)) NB

variable (R H) in
/-- **The frame on top of an empty stack**: of kind `1`, the frame of no node. -/
def idleFrame : WFrame (LiftSt H R.Perms) St := (1, 0, 0, 0, (1, 1, 1), default)

/-- **The frame on top of the walk at the lifts after `i` steps**: the walk fold on the first `i` units of the fuel, the
idle frame on an empty stack. -/
def topAfterProgram : Program ((ℕ × Unit) × (((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ))
    (WFrame (LiftSt H R.Perms) St) (prodBitEncoding (prodBitEncoding NB unitBitEncoding) XI)
    (wgFrBits (liftStBits R H) eSt) :=
  let I := prodBitEncoding (prodBitEncoding NB unitBitEncoding) XI
  let i : Program _ ℕ I NB := (projectFirst _ _).comp (projectFirst _ _)
  let x : Program _ (((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ) I XI := projectSecond _ _
  let ei : Program _ (E × WgSt (LiftSt H R.Perms) St T) I (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB)) :=
    (projectFirst _ _).comp ((projectFirst _ _).comp x)
  let us : Program _ (List Unit) I (listBitEncoding unitBitEncoding) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp x)
  let stk : Program _ (List (WFrame (LiftSt H R.Perms) St)) I (listBitEncoding (wgFrBits (liftStBits R H) eSt)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp
      ((WFP).comp (ei.fanout ((takeFramedList unitBitEncoding).comp (i.fanout us)))))
  getDP (constant I NB 0) stk (idleFrame R H)

/-- Running `topAfterProgram` reads the top after the first `i` steps. -/
theorem topAfterProgram_run (i : ℕ) (u : Unit) (env : E) (init : WgSt (LiftSt H R.Perms) St T) (us : List Unit) (p : ℕ) :
    (topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset Cf ef).run ((i, u), (((env, init), us), p)) =
      ((WFP).run ((env, init), us.take i)).2.1.getD 0 (idleFrame R H) := by
  simp [topAfterProgram]

/-- **The test of a frame of kind `0` at the token of the input.** -/
def nodeTestProgram : Program (WFrame (LiftSt H R.Perms) St × (((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ)) Bool
    (prodBitEncoding (wgFrBits (liftStBits R H) eSt) XI) BB :=
  let I := prodBitEncoding (wgFrBits (liftStBits R H) eSt) XI
  let kind : Program _ ℕ I NB := (projectFirst _ _).comp (projectFirst _ _)
  let tok : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let p : Program _ ℕ I NB := (projectSecond _ _).comp (projectSecond _ _)
  ifProgram (isNatProgram kind 0) (equal.comp (tok.fanout p)) (constant I BB false)

omit [Group H] [Inhabited St] in
/-- Running `nodeTestProgram` tests whether a frame is an idle node frame at the given node. -/
theorem nodeTestProgram_run (fr : WFrame (LiftSt H R.Perms) St)
    (x : ((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ) :
    (nodeTestProgram eSt T LB eE).run (fr, x) = decide (fr.1 = 0 ∧ fr.2.1 = x.2) := by
  by_cases h : fr.1 = 0 <;> simp [nodeTestProgram, h, equal_run]

/-- **The frame of the node at a token** (Lemmas 14.36 and 14.37): the first frame of kind `0` at
the token on top of the
walk at the lifts after `0, 1, …` steps, one per unit of the fuel; the idle frame if there is none. -/
def visitFrameP : Program (((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ) (WFrame (LiftSt H R.Perms) St) XI
    (wgFrBits (liftStBits R H) eSt) :=
  let us : Program _ (List Unit) XI (listBitEncoding unitBitEncoding) := (projectSecond _ _).comp (projectFirst _ _)
  let tops : Program _ (List (WFrame (LiftSt H R.Perms) St)) XI (listBitEncoding (wgFrBits (liftStBits R H) eSt)) :=
    (mapFramedList (topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP
      islandColP tkP drP ctProgram reset Cf ef)).comp
        ((attachRetainedToFramedList (prodBitEncoding NB unitBitEncoding) XI).comp
          (((enumerateFramedList unitBitEncoding).comp us).fanout (Program.identity XI)))
  (optionGetD (wgFrBits (liftStBits R H) eSt) (idleFrame R H)).comp
    ((findProgram (nodeTestProgram eSt T LB eE)).comp (tops.fanout (Program.identity XI)))

/-- Running `visitFrameP` computes the visit frame. -/
theorem visitFrameProgram_run (env : E) (init : WgSt (LiftSt H R.Perms) St T) (us : List Unit) (p : ℕ) :
    (visitFrameP eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset Cf ef).run (((env, init), us), p) =
      (((us.mapIdx fun i u => (i, u)).map fun a => (topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP
        outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram reset Cf ef).run (a, (((env, init), us), p))).find?
          fun fr => (nodeTestProgram eSt T LB eE).run (fr, (((env, init), us), p))).getD (idleFrame R H) := by
  simp only [visitFrameP, Program.comp_run, Program.fanout_run, Program.identity_run, findProgram_run,
    mapFramedList_run, attachRetainedToFramedList_run, enumerateFramedList_run, projectFirst_run, projectSecond_run,
    optionGetD_run, List.map_map]
  rfl

variable {d : ℕ} {code : R.Perms ↪ Fin d} {inProgram outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {isIslandC : CExpr S → Bool} {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d}
  {z : Z} {Inv : (AL z).Sel → Prop} {y : List (Fin d)} {enc : (AL z).Sel → St}
  {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Fin M.blocks → T.Entry}
  {C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Prop}
  {C' : CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → Prop} {lift : Fin n → H}

/-- **The program of the frame of a node returns the frame of the node at its token, with its flow
condition** (Lemmas 14.36 and 14.37): at the environment of the walk at the lifts with the frame of
the root, where the leaf programs
compute
the leaf functions, the programs of the terms their operations, and the walk fold on the first `i` units of a fuel of at
least the steps of the walk iterates the walk `i` times, at the token of the root of a node reached from the root the
program returns a frame of kind `0` at the token, with the offset of the node, holding the node. -/
theorem visitFrameP_run_visit_fl (env : E)
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y (fun p => tagP.run (env, p))
      (fun p => startP.run (env, p)) (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p))
      (fun p => inPP.run (env, p)) (fun p => outPP.run (env, p)) (fun p ρ => topP.run (env, (p, ρ)))
      (fun p => islP.run (env, p)) (fun p => occP.run (env, p)) v₀.node)
    (lv : WalkLeavesL code act inProgram outP ws (AL z) (HoutL z) T HL carries isIslandC enc Inv C C' y
      (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (env, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) v₀.node)
    (ops : WalkOpsL act (AL z) (HoutL z) enc Inv lift (fun σ n => tkP.run (env, (σ, n)))
      (fun σ n => drP.run (env, (σ, n))) (fun g l τ => mvSP.run (env, (g, (l, τ)))) (fun a b => ctProgram.run (a, b)))
    (hact1 : ∀ t, act t 1 = 1) (hact' : ∀ g, act 1 g = g)
    (hone : CompRelifts code act inProgram outP ws (AL z) (HoutL z) carries isIslandC Inv C C' lift)
    {st₀ : LiftSt H R.Perms} {σ₀ : (AL z).Sel}
    (h₀ : VisitAt inProgram AL v₀ z Inv y v₀ 0 0 st₀ σ₀)
    (hfl₀ : FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift v₀.node (yseg y 0 v₀.node) v₀.off
      st₀.1 st₀.2.1 st₀.2.2 σ₀)
    (us : List Unit) (hus : stepsF isIslandC carries v₀.node ≤ us.length)
    (hfold : ∀ i, i ≤ us.length →
      (WFP).run ((env, ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])), us.take i) =
        (env, (wStepLE eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
          drP ctProgram env)^[i] ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])))
    {v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries isIslandC v₀ v q) :
    ∃ (vb : ℕ) (st : LiftSt H R.Perms) (σ : (AL z).Sel),
      (visitFrameP eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
          ctProgram reset Cf ef).run (((env, ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])), us),
            rootAt q v.node) = (0, rootAt q v.node, vb, v.off, st, enc σ) ∧
        VisitAt inProgram AL v₀ z Inv y v q vb st σ ∧
        FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift v.node (yseg y vb v.node) v.off st.1
          st.2.1 st.2.2 σ := by
  have hW := wStepLE_eq eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP
    tkP drP ctProgram env
  have htop : ∀ i, i ≤ us.length → ∀ u : Unit,
      (topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset Cf ef).run ((i, u), (((env, ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])), us),
          rootAt q v.node)) =
        ((wStepLE eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
          ctProgram env)^[i] ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])).1.getD 0 (idleFrame R H) := by
    intro i hi u
    rw [topAfterProgram_run, hfold i hi]
  obtain ⟨k, K, Rs, vb, st, σ, he, hk, hvis, -⟩ := visit_reached lay lv ops hact1 hact' hone h₀ hfl₀ hv
  rw [← hW] at he
  have hpos := stepsF_pos (isIslandC := isIslandC) (carries := carries) v.node
  have hkL : ((wStepLE eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
      drP ctProgram env)^[k] ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])).1.getD 0 (idleFrame R H) ∈
      (us.mapIdx fun i u => (i, u)).map fun a => (topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP
        topP mvSP leafRP leafOP islandColP tkP drP ctProgram reset Cf ef).run (a, (((env,
          ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])), us), rootAt q v.node)) := by
    rw [List.mem_map]
    exact ⟨(k, us[k]), List.mem_mapIdx.mpr ⟨k, by omega, rfl⟩, htop k (by omega) _⟩
  rw [visitFrameProgram_run]
  set X := (((env, ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])), us), rootAt q v.node) with hX
  set Ls := (us.mapIdx fun i u => (i, u)).map fun a => (topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP
    outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram reset Cf ef).run (a, X) with hLs
  have hsome : (Ls.find? fun fr => (nodeTestProgram eSt T LB eE).run (fr, X)).isSome := by
    refine List.find?_isSome.mpr ⟨_, hkL, ?_⟩
    rw [nodeTestProgram_run, he]
    simp [hX]
  obtain ⟨fr, hfind⟩ := Option.isSome_iff_exists.mp hsome
  rw [hfind, Option.getD_some]
  have hpfr := List.find?_some hfind
  rw [nodeTestProgram_run] at hpfr
  obtain ⟨h0, htok⟩ := of_decide_eq_true hpfr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ha
  rw [htop i hi.le] at h0 htok ⊢
  by_cases hiF : i ≤ stepsF isIslandC carries v₀.node
  · obtain ⟨Kf, Rf, heq, hgood⟩ := trace_visits_fl lay lv ops hact1 hact' hone v₀.node v₀ 0 0 st₀ σ₀ [] [] rfl
      RowVisitsAt.root h₀
      hfl₀ i hiF
    rw [← hW] at heq
    rw [heq] at h0 htok ⊢
    simp only [List.append_nil] at h0 htok ⊢
    cases Kf with
    | nil => simp [idleFrame] at h0
    | cons fr Kf =>
        simp only [List.getD_cons_zero] at h0 htok ⊢
        obtain ⟨v', q', hv', vb', st', σ', rfl, hvis', hfl'⟩ := hgood fr List.mem_cons_self h0
        have hl := tokens_length_pos v.node
        have hl' := tokens_length_pos v'.node
        simp only [rootAt, hX] at htok
        obtain ⟨rfl, rfl⟩ := RowVisitsAt.eq_of_end v₀.node v₀ rfl hv' hv (by omega)
        exact ⟨vb', st', σ', rfl, hvis', hfl'⟩
  · exfalso
    have hrun := walk_fullL lay lv ops hone v₀.node 0 0 SubAt.refl v₀.off st₀ σ₀ [] [] h₀.2.2.1 hfl₀
    rw [← hW] at hrun
    rw [iterate_phase _ (stepsF isIslandC carries v₀.node) i _ (by omega), hrun, hW] at h0
    unfold wStepL at h0
    rw [iterate_wStepG_nil] at h0
    simp [idleFrame] at h0

/-- **At a token that is the root of no node reached from the root, the program of the frame of a node returns the
idle frame**: every frame of kind `0` on top of the walk is the frame of a node reached from the root at the token of
its root (`trace_visits`), and after the walk the stack is empty. -/
theorem visitFrameProgram_run_idle (env : E)
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y (fun p => tagP.run (env, p))
      (fun p => startP.run (env, p)) (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p))
      (fun p => inPP.run (env, p)) (fun p => outPP.run (env, p)) (fun p ρ => topP.run (env, (p, ρ)))
      (fun p => islP.run (env, p)) (fun p => occP.run (env, p)) v₀.node)
    (lv : WalkLeavesL code act inProgram outP ws (AL z) (HoutL z) T HL carries isIslandC enc Inv C C' y
      (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (env, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) v₀.node)
    (ops : WalkOpsL act (AL z) (HoutL z) enc Inv lift (fun σ n => tkP.run (env, (σ, n)))
      (fun σ n => drP.run (env, (σ, n))) (fun g l τ => mvSP.run (env, (g, (l, τ)))) (fun a b => ctProgram.run (a, b)))
    (hact1 : ∀ t, act t 1 = 1) (hact' : ∀ g, act 1 g = g)
    (hone : CompRelifts code act inProgram outP ws (AL z) (HoutL z) carries isIslandC Inv C C' lift)
    {st₀ : LiftSt H R.Perms} {σ₀ : (AL z).Sel}
    (h₀ : VisitAt inProgram AL v₀ z Inv y v₀ 0 0 st₀ σ₀)
    (hfl₀ : FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift v₀.node (yseg y 0 v₀.node) v₀.off
      st₀.1 st₀.2.1 st₀.2.2 σ₀)
    (us : List Unit)
    (hfold : ∀ i, i ≤ us.length →
      (WFP).run ((env, ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])), us.take i) =
        (env, (wStepLE eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
          drP ctProgram env)^[i] ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])))
    (p : ℕ) (hp : ∀ (v : RowVisit S H Z (fun z => (AL z).Sel) d) q,
      RowVisitsAt code act inProgram outP ws AL HoutL carries isIslandC v₀ v q → rootAt q v.node ≠ p) :
    (visitFrameP eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
        ctProgram reset Cf ef).run (((env, ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])), us), p) =
      idleFrame R H := by
  have hW := wStepLE_eq eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP
    tkP drP ctProgram env
  rw [visitFrameProgram_run]
  set X := (((env, ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])), us), p) with hX
  have hnone : ((us.mapIdx fun i u => (i, u)).map fun a => (topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP
      inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram reset Cf ef).run (a, X)).find?
        (fun fr => (nodeTestProgram eSt T LB eE).run (fr, X)) = none := by
    rw [List.find?_eq_none]
    intro fr hfr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hfr
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ha
    rw [nodeTestProgram_run, hX, topAfterProgram_run, hfold i hi.le]
    simp only [decide_eq_true_eq, not_and]
    intro h0 htok
    by_cases hiF : i ≤ stepsF isIslandC carries v₀.node
    · obtain ⟨Kf, Rf, heq, hgood⟩ := trace_visits lay lv ops hact1 hact' hone v₀.node v₀ 0 0 st₀ σ₀ [] [] rfl
        RowVisitsAt.root h₀ hfl₀ i hiF
      rw [← hW] at heq
      rw [heq] at h0 htok
      simp only [List.append_nil] at h0 htok
      cases Kf with
      | nil => simp [idleFrame] at h0
      | cons fr Kf =>
          simp only [List.getD_cons_zero] at h0 htok
          obtain ⟨v', q', hv', vb', st', σ', rfl, -⟩ := hgood fr List.mem_cons_self h0
          exact hp v' q' hv' htok
    · have hrun := walk_fullL lay lv ops hone v₀.node 0 0 SubAt.refl v₀.off st₀ σ₀ [] [] h₀.2.2.1 hfl₀
      rw [← hW] at hrun
      rw [iterate_phase _ (stepsF isIslandC carries v₀.node) i _ (by omega), hrun, hW] at h0
      unfold wStepL at h0
      rw [iterate_wStepG_nil] at h0
      simp [idleFrame] at h0
  rw [hnone, Option.getD_none]

end Programs

end SymPlGH.Evaluation.Odd.Record.EvenProg
