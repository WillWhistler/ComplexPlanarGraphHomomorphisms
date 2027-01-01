module

public import SymPlGH.Paper.Section14PlusDiscFamilyFinish
public import SymPlGH.Paper.Section14RecordPlusDecoProgramTokens

/-!
# The written-out local tensor in the port of a disc, from its tokens (Lemma 14.36)

The local tensor in the port of a disc of `D⁺`, written out as a compressed expression (`flatten`), has the postfix
tokens of its parts, of the identities on its strings and of the cups of its strings. From a symbolic local tensor
whose strings are short they are read off its symbolic tokens, the strings spelled from the windows of the program of
the expansion (`sFlatT`, `sFlatT_rel`), by one pass over the tokens in reverse order with a stack of the tokens of
the finished parts (`rpStep`, `rpFold`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (WInfo windowsOf)

variable {P : PlusData}

/-- The first half of a list. -/
def halfL {α : Type} (w : List α) : List α := w.take (w.length / 2)

section Flat

variable (b : ℕ) (wins : List WInfo) (e0 : ℕ) (lf : Letter → ℕ)

/-- The tokens of a part of a local tensor in a port: its expression for a local tensor, the cup of the first half of
its target otherwise. -/
def pieceToks (a : SPiece P) : List CToken :=
  if a.kind = .local then (a.expr.getD (.identity (0, false))).tokens
  else cupPortsT e0 ((halfL (sCapW b wins a.tgt)).map fun l => (lf l, false))

/-- The tokens of the identity on a string. -/
def identToks (w : List SItem) : List CToken := idPortsT e0 ((sCapW b wins w).map fun l => (lf l, false))

/-- **The postfix tokens of a symbolic composite written out**, the strings spelled from the windows. -/
def sFlatT : STerm P → List CToken
  | .atom a => pieceToks b wins e0 lf a
  | .ident w => identToks b wins e0 lf w
  | .comp f g => sFlatT f ++ sFlatT g ++ [compTok]
  | .tensor f g => sFlatT f ++ sFlatT g ++ [tensTok]

/-- The tokens of a leaf token. -/
def leafTokOf (t : DTok P) : List CToken :=
  if t.1 = 9 then pieceToks b wins e0 lf (t.2.2.1.getD ⟨.local, none, [], []⟩) else identToks b wins e0 lf (t.2.1.headD [])

/-- **One step of the pass in reverse order**: a composite or a juxtaposition joins the two finished parts on top. -/
def rpStep (st : List (List CToken)) (t : DTok P) : List (List CToken) :=
  if t.1 = 11 then (st.getD 0 [] ++ st.getD 1 [] ++ [compTok]) :: st.drop 2
  else if t.1 = 12 then (st.getD 0 [] ++ st.getD 1 [] ++ [tensTok]) :: st.drop 2
  else if t.1 = 9 ∨ t.1 = 10 then leafTokOf b wins e0 lf t :: st
  else st

/-- **The pass in reverse order over the tokens of a composite puts its written-out tokens on the stack.** -/
theorem rpFold : ∀ (l : STerm P) (st : List (List CToken)),
    (Term.stoks l).reverse.foldl (rpStep b wins e0 lf) st = sFlatT b wins e0 lf l :: st
  | .atom a, st => by simp [Term.stoks, rpStep, leafTokOf, sFlatT]
  | .ident w, st => by simp [Term.stoks, rpStep, leafTokOf, sFlatT]
  | .comp f g, st => by
      simp only [Term.stoks, List.reverse_cons, List.reverse_append, List.foldl_append]
      rw [rpFold g, rpFold f]
      simp [rpStep, sFlatT]
  | .tensor f g, st => by
      simp only [Term.stoks, List.reverse_cons, List.reverse_append, List.foldl_append]
      rw [rpFold g, rpFold f]
      simp [rpStep, sFlatT]

end Flat

/-! ## The written-out local tensor -/

/-- **The strings of a symbolic composite are short**: every port of an identity and of the target of a part has at
most `b` letters. -/
def PortsShort (Cat : PlusCatalogue P) (ws : WordProgram) (b : ℕ) : STerm P → Prop
  | .atom a => a.kind ≠ .local → ∀ q ∈ a.tgt, (portWordAt (Cat.plusProgram ws) q).length ≤ b
  | .ident w => ∀ q ∈ w, (portWordAt (Cat.plusProgram ws) q).length ≤ b
  | .comp f g => PortsShort Cat ws b f ∧ PortsShort Cat ws b g
  | .tensor f g => PortsShort Cat ws b f ∧ PortsShort Cat ws b g

variable (Cat : PlusCatalogue P) (ws : WordProgram) (b : ℕ)

/-- **The written-out tokens of a symbolic local tensor in a port with short strings are those of the local tensor
it spells.** -/
theorem sFlatT_rel : ∀ {l : STerm P} {l' : Term Letter (Piece P)}, TermRel (spellW Cat ws) (LocalRep Cat ws) l l' →
    PortsShort Cat ws b l →
    sFlatT b (windowsOf b (Cat.plusProgram ws)) (Cat.emptyAddr ws) (Cat.leafAddr ws) l = (flatten Cat ws l').tokens
  | .atom a, .atom a', h, hs => by
      simp only [sFlatT, flatten, pieceToks]
      split_ifs with hk
      · rw [h.2.1 hk]; rfl
      · obtain ⟨X, hX⟩ := h.2.2 hk
        have ht : spellW Cat ws a.tgt = a'.tgt := h.1.2.2.1
        rw [sCapW_spell Cat ws b _ (hs hk), ht, hX]
        simp only [plusKinds, halfL, List.length_append]
        have hd : (WordNode.dualWord X).length = X.length := by simp [WordNode.dualWord]
        rw [hd, show (X.length + X.length) / 2 = X.length by omega, List.take_left]
        rw [tokens_cupPorts]
        rfl
  | .ident w, .ident w', h, hs => by
      simp only [sFlatT, flatten, identToks]
      rw [sCapW_spell Cat ws b _ hs, show spellW Cat ws w = w' from h, tokens_idPorts]
      rfl
  | .comp f g, .comp f' g', h, hs => by
      simp only [sFlatT, flatten, CExpr.tokens]
      rw [sFlatT_rel h.1 hs.1, sFlatT_rel h.2 hs.2]
  | .tensor f g, .tensor f' g', h, hs => by
      simp only [sFlatT, flatten, CExpr.tokens]
      rw [sFlatT_rel h.1 hs.1, sFlatT_rel h.2 hs.2]
  | .atom _, .ident _, h, _ => h.elim
  | .atom _, .comp _ _, h, _ => h.elim
  | .atom _, .tensor _ _, h, _ => h.elim
  | .ident _, .atom _, h, _ => h.elim
  | .ident _, .comp _ _, h, _ => h.elim
  | .ident _, .tensor _ _, h, _ => h.elim
  | .comp _ _, .atom _, h, _ => h.elim
  | .comp _ _, .ident _, h, _ => h.elim
  | .comp _ _, .tensor _ _, h, _ => h.elim
  | .tensor _ _, .atom _, h, _ => h.elim
  | .tensor _ _, .ident _, h, _ => h.elim
  | .tensor _ _, .comp _ _, h, _ => h.elim

/-! ## Short strings from a short written-out local tensor -/

theorem length_idPorts_tokens : ∀ ps : List (ℕ × Bool), ps.length ≤ (Cat.idPorts ws ps).tokens.length
  | [] => by simp
  | [p] => by simp [PlusCatalogue.idPorts, CExpr.tokens]
  | p :: q :: ps => by
      have := length_idPorts_tokens (q :: ps)
      have e : Cat.idPorts ws (p :: q :: ps) = .tensor (.identity p) (Cat.idPorts ws (q :: ps)) := rfl
      rw [e, CExpr.tokens]
      simp only [List.length_append, List.length_cons] at this ⊢
      simp [CExpr.tokens]; omega

theorem length_cupPorts_tokens : ∀ ps : List (ℕ × Bool), ps.length ≤ (Cat.cupPorts ws ps).tokens.length
  | [] => by simp
  | [p] => by simp [PlusCatalogue.cupPorts, CExpr.tokens]
  | p :: q :: ps => by
      have := length_cupPorts_tokens (q :: ps)
      have e : Cat.cupPorts ws (p :: q :: ps) = .comp (.cup p) (.tensor (.identity p)
          (.tensor (Cat.cupPorts ws (q :: ps)) (.identity (p.1, !p.2)))) := rfl
      rw [e]
      simp only [CExpr.tokens, List.length_append, List.length_cons] at this ⊢
      omega

theorem port_le_spell {w : List SItem} {q : SItem} (hq : q ∈ w) :
    (portWordAt (Cat.plusProgram ws) q).length ≤ (spellW Cat ws w).length := by
  unfold spellW
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)

/-- **A written-out local tensor with at most `b` tokens has short strings** (at most `2 b` letters per port). -/
theorem portsShort_of_tokens : ∀ {l : STerm P} {l' : Term Letter (Piece P)},
    TermRel (spellW Cat ws) (LocalRep Cat ws) l l' → (flatten Cat ws l').tokens.length ≤ b →
    PortsShort Cat ws (2 * b) l
  | .atom a, .atom a', h, hb => by
      intro hk q hq
      obtain ⟨X, hX⟩ := h.2.2 hk
      have ht : spellW Cat ws a.tgt = a'.tgt := h.1.2.2.1
      have h1 := port_le_spell Cat ws hq
      rw [ht, hX] at h1
      simp only [flatten, hX, plusKinds] at hb
      have h2 := length_cupPorts_tokens Cat ws (leafPorts Cat ws X)
      have hd : (WordNode.dualWord X).length = X.length := by simp [WordNode.dualWord]
      simp only [plusKinds, List.length_append, hd] at h1
      have h3 : (leafPorts Cat ws X).length = X.length := by simp [leafPorts]
      omega
  | .ident w, .ident w', h, hb => by
      intro q hq
      have h1 := port_le_spell Cat ws hq
      rw [show spellW Cat ws w = w' from h] at h1
      simp only [flatten] at hb
      have h2 := length_idPorts_tokens Cat ws (leafPorts Cat ws w')
      have h3 : (leafPorts Cat ws w').length = w'.length := by simp [leafPorts]
      omega
  | .comp f g, .comp f' g', h, hb => by
      simp only [flatten, CExpr.tokens, List.length_append] at hb
      exact ⟨portsShort_of_tokens h.1 (by omega), portsShort_of_tokens h.2 (by omega)⟩
  | .tensor f g, .tensor f' g', h, hb => by
      simp only [flatten, CExpr.tokens, List.length_append] at hb
      exact ⟨portsShort_of_tokens h.1 (by omega), portsShort_of_tokens h.2 (by omega)⟩
  | .atom _, .ident _, h, _ => h.elim
  | .atom _, .comp _ _, h, _ => h.elim
  | .atom _, .tensor _ _, h, _ => h.elim
  | .ident _, .atom _, h, _ => h.elim
  | .ident _, .comp _ _, h, _ => h.elim
  | .ident _, .tensor _ _, h, _ => h.elim
  | .comp _ _, .atom _, h, _ => h.elim
  | .comp _ _, .ident _, h, _ => h.elim
  | .comp _ _, .tensor _ _, h, _ => h.elim
  | .tensor _ _, .atom _, h, _ => h.elim
  | .tensor _ _, .ident _, h, _ => h.elim
  | .tensor _ _, .comp _ _, h, _ => h.elim

end SymPlGH.Paper.Section14Record
