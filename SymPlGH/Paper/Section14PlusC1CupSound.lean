module

public import SymPlGH.Paper.Section14PlusC1CupT

/-!
# The rows of the cups read their cups (Lemma 14.36)

At a node standing in `D⁺`, every row of its disc lies on a path into a local tensor `Λ'` of the family of the disc
with seams (`LamIn`), with the cup of a string `X` at the steps of the row inside `Λ'` and at its first leaf there
(`AtomOff`), and the letters of `D⁺` of the row cover `X`, each a letter of a cup of `D⁺` with the letter of `X`
(`RowT`); likewise for the rows of its construction (C1) and of its local tensor in its port (`Record.cupRows_sound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Ins

variable {W A : Type} {K : Kinds W A}

/-- **A path into a local tensor after the cups of the blocks are placed.** -/
theorem LamIn.insertCups : ∀ (d : Disc W A) (n : ℕ) (Xs : List (List W)) {Q : List Step} {l : Term W A}
    {s : List Step}, LamIn d Q l s → LamIn (d.insertCups K n Xs) (insTChain K d n Xs Q) l s
  | _, _, [], _, _, _, h => h
  | d, n, X :: Xs, _, _, _, h => LamIn.insertCups (d.insertCup K n X) (n + X.length) Xs (LamIn.insertCup h n X).1

end Ins

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The port of a cup of `D⁺` of a row**: a node of the program of the expansion, undualized (the cup of a node, a
cup placed in a front). -/
def CupSrc (q : ℕ × Bool) : Prop := ∃ p', q = (Cat.flatAddr r.program p', false)

/-- **The letters of `D⁺` of a row cover the letters of the cup `X`**, each a letter of a cup of `D⁺` with the letter
of `X` there, the port of the cup being a node of the program. -/
def RowT (c : CupRow) (X : Word) : Prop :=
  (match c.2.2.2.2 with
    | .cup len st => len = X.length ∧ st = 0
    | .cups ls => ∀ g < X.length, cupGroupIndex ls c.2.2.1 (cupGroupInv ls c.2.2.1 g) = some g
    | _ => False) ∧
  ∀ g < X.length, ∃ w b, ((cupLetter c g).1, CExpr.cup (w, b)) ∈ leavesFrom (Record.plusD Cat K r) 0 ∧
    (portWordAt (Cat.plusProgram r.program) (w, b))[(cupLetter c g).2]? = X[g]? ∧ CupSrc Cat r (w, b)

/-- A row of a disc reads a cup in a local tensor `Λ'` of its family. -/
def DiscRowOK (Δ : Disc Letter (Piece P)) (c : CupRow) : Prop :=
  ∃ l X s, s.length = c.2.1 ∧ LamIn Δ c.1 l s ∧
    AtomOff Cat r.program l s ((plusKinds Cat r.program).cup X) c.2.2.2.1 ∧ RowT Cat K r c X

/-- A row of a construction (C1) reads a cup in a local tensor `Λ'` of its family. -/
def BodyRowOK (b : Body Letter (Piece P)) (c : CupRow) : Prop :=
  ∃ l X s, s.length = c.2.1 ∧ LamInB b c.1 l s ∧
    AtomOff Cat r.program l s ((plusKinds Cat r.program).cup X) c.2.2.2.1 ∧ RowT Cat K r c X

/-- A row of a local tensor in its port reads a cup of it. -/
def PortRowOK (t : Term Letter (Piece P)) (c : CupRow) : Prop :=
  ∃ X, AtomOff Cat r.program t c.1 ((plusKinds Cat r.program).cup X) c.2.2.2.1 ∧ RowT Cat K r c X

/-- **The rows of the node `i` standing at the leaf `o` read their cups.** -/
def Record.CupSoundAt (i o : ℕ) : Prop :=
  WrapNodeAt Cat K r i o →
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ c ∈ (Record.cupRows Cat K r leg cands i o).1, DiscRowOK Cat K r Δ c) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      ∀ c ∈ (Record.cupRows Cat K r leg cands i o).2.1, BodyRowOK Cat K r b c) ∧
    (∀ t, (Record.partsAt' Cat leg cands K r i).port = some t →
      ∀ c ∈ (Record.cupRows Cat K r leg cands i o).2.2, PortRowOK Cat K r t c)

variable {Cat K r}

theorem discRowOK_pref {Δ Δ' : Disc Letter (Piece P)} (pre : List Step)
    (hf : ∀ {Q l s}, LamIn Δ Q l s → LamIn Δ' (pre ++ Q) l s) {c : CupRow} (h : DiscRowOK Cat K r Δ c) :
    DiscRowOK Cat K r Δ' (pre ++ c.1, c.2) := by
  obtain ⟨l, X, s, h1, h2, h3, h4⟩ := h
  exact ⟨l, X, s, h1, hf h2, h3, h4⟩

theorem discRowOK_body {Δ : Disc Letter (Piece P)} {b : Body Letter (Piece P)} (pre : List Step)
    (hf : ∀ {Q l s}, LamInB b Q l s → LamIn Δ (pre ++ Q) l s) {c : CupRow} (h : BodyRowOK Cat K r b c) :
    DiscRowOK Cat K r Δ (pre ++ c.1, c.2) := by
  obtain ⟨l, X, s, h1, h2, h3, h4⟩ := h
  exact ⟨l, X, s, h1, hf h2, h3, h4⟩

theorem bodyRowOK_pref {b b' : Body Letter (Piece P)} (pre : List Step)
    (hf : ∀ {Q l s}, LamInB b Q l s → LamInB b' (pre ++ Q) l s) {c : CupRow} (h : BodyRowOK Cat K r b c) :
    BodyRowOK Cat K r b' (pre ++ c.1, c.2) := by
  obtain ⟨l, X, s, h1, h2, h3, h4⟩ := h
  exact ⟨l, X, s, h1, hf h2, h3, h4⟩

theorem bodyRowOK_disc {Δ : Disc Letter (Piece P)} {c : CupRow} (h : DiscRowOK Cat K r Δ c) :
    BodyRowOK Cat K r (.disc Δ .nil) ([Step.tens_l] ++ c.1, c.2) := by
  obtain ⟨l, X, s, h1, h2, h3, h4⟩ := h
  exact ⟨l, X, s, h1, .disc h2, h3, h4⟩

theorem forall_prefR {pre : List Step} {cs : List CupRow} {p : CupRow → Prop}
    (h : ∀ c ∈ cs, p (pre ++ c.1, c.2)) : ∀ c ∈ cupPrefR pre cs, p c := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact h c0 hc0

theorem forall_append {cs ds : List CupRow} {p : CupRow → Prop} (h : ∀ c ∈ cs, p c) (h' : ∀ c ∈ ds, p c) :
    ∀ c ∈ cs ++ ds, p c := fun c hc => (List.mem_append.mp hc).elim (h c) (h' c)

/-- **The rows of a local tensor in its port as rows of the disc whose local tensor it is.** -/
theorem discRowOK_lam {u : Word} {l : Term Letter (Piece P)} {b : Body Letter (Piece P)} {c : CupRow}
    (h : PortRowOK Cat K r l c) :
    DiscRowOK Cat K r (.local u (some l) b) (Step.compL :: c.1, c.1.length, c.2.2) := by
  obtain ⟨X, h1, h2⟩ := h
  exact ⟨l, X, c.1, rfl, .lam, h1, h2⟩

end SymPlGH.Paper.Section14Composite
