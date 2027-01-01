module

public import SymPlGH.Paper.Section14RecordPlusExpand
public import SymPlGH.Paper.Section14RecordPlusClose
public import SymPlGH.Even.Direct.Compile.CompileProgramTokens

/-!
# The tokens of the expansion `D⁺` (Section 14.10, 'The expansion of the closed diagram')

The expansion of a closed record is computed on the postfix tokens of its compressed expressions (`CExpr.tokens`,
the bit encoding `compressBits`). This file writes the tokens of the pieces of the expansion without recursion on
the pieces themselves: a nested piece `pre x xs ++ T xs ++ post x` is the concatenation of its fronts, its core and
its backs (`nestT_eq`).

* `idPortsT`, `cupPortsT`, `capPortsT`, `crossLeftT`, `crossRightT`: the tokens of the identities, cups, caps and
  crossings of a list of ports;
* `readsAtT`, `wrapOccT`: the tokens of a local tensor with its legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

/-! ## Nested pieces -/

section Nest

variable {α : Type} (pre : α → List α → List CToken) (post : α → List CToken) (base : List CToken)

/-- A nested piece: the front of the first entry, the piece of the rest, the back of the first entry. -/
def nestT : List α → List CToken
  | [] => base
  | x :: xs => pre x xs ++ nestT xs ++ post x

/-- The entries of a list with the entries after them. -/
def withRest : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: withRest xs

theorem withRest_eq_map_drop (l : List α) :
    withRest l = (List.range l.length).filterMap fun k => (l[k]?).map fun x => (x, l.drop (k + 1)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [withRest, ih, List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
      simp [List.filterMap_map]

/-- **A nested piece is its fronts, its core and its backs.** -/
theorem nestT_eq (l : List α) :
    nestT pre post base l = (withRest l).flatMap (fun p => pre p.1 p.2) ++ base ++ l.reverse.flatMap post := by
  induction l with
  | nil => simp [nestT, withRest]
  | cons x xs ih => simp [nestT, withRest, ih, List.flatMap_append]

variable (core : α → List CToken)

/-- A nested piece around the last entry: the front of the first entry (with the entries after it), the piece of the
rest, the back of the first entry; the core at the last entry. -/
def nestLastT : List α → List CToken
  | [] => []
  | [x] => core x
  | x :: y :: xs => pre x (y :: xs) ++ nestLastT (y :: xs) ++ post x

/-- **A nested piece around the last entry is its fronts, its core and its backs.** -/
theorem nestLastT_eq : ∀ (x : α) (l : List α),
    nestLastT pre post core (x :: l) = ((withRest (x :: l)).dropLast).flatMap (fun p => pre p.1 p.2) ++
      core ((x :: l).getLast (List.cons_ne_nil x l)) ++ ((x :: l).dropLast.reverse).flatMap post
  | x, [] => by simp [nestLastT, withRest]
  | x, y :: xs => by
      rw [nestLastT, nestLastT_eq y xs]
      simp [withRest, List.flatMap_append]

end Nest

/-! ## Identities, cups, caps and crossings of ports -/

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The tokens of the identity on a list of ports. -/
def idPortsT (e0 : ℕ) (ps : List (ℕ × Bool)) : List CToken :=
  if ps = [] then [idTok (e0, false)] else ps.map idTok ++ List.replicate (ps.length - 1) tensTok

theorem tokens_idPorts : ∀ ps : List (ℕ × Bool), (Cat.idPorts ws ps).tokens = idPortsT (Cat.emptyAddr ws) ps
  | [] => rfl
  | [p] => rfl
  | p :: q :: ps => by
      rw [PlusCatalogue.idPorts, CExpr.tokens, tokens_idPorts (q :: ps)]
      simp [idPortsT, CExpr.tokens, List.replicate_succ']
      all_goals simp

/-- The front of a cup of ports. -/
def cupPre (p : ℕ × Bool) (_ : List (ℕ × Bool)) : List CToken := [cupTok p, idTok p]

/-- The back of a cup of ports. -/
def cupPost (p : ℕ × Bool) : List CToken := [idTok (p.1, !p.2), tensTok, tensTok, compTok]

/-- The tokens of the cup of a list of ports. -/
def cupPortsT (e0 : ℕ) (ps : List (ℕ × Bool)) : List CToken :=
  if ps = [] then [idTok (e0, false)] else nestLastT cupPre cupPost (fun q => [cupTok q]) ps

theorem tokens_cupPorts : ∀ ps : List (ℕ × Bool), (Cat.cupPorts ws ps).tokens = cupPortsT (Cat.emptyAddr ws) ps
  | [] => rfl
  | [p] => rfl
  | p :: q :: ps => by
      rw [PlusCatalogue.cupPorts, CExpr.tokens, CExpr.tokens, CExpr.tokens, CExpr.tokens, CExpr.tokens,
        tokens_cupPorts (q :: ps)]
      simp [cupPortsT, nestLastT, cupPre, cupPost, CExpr.tokens]
      all_goals simp

/-- The front of a cap of ports. -/
def capPre (e0 : ℕ) (p : ℕ × Bool) (ps : List (ℕ × Bool)) : List CToken :=
  idPortsT e0 (dualPorts ps) ++ capTok p :: (idPortsT e0 ps ++ [tensTok, tensTok])

/-- The tokens of the cap of a list of ports. -/
def capPortsT (e0 : ℕ) (ps : List (ℕ × Bool)) : List CToken :=
  if ps = [] then [idTok (e0, false)] else nestLastT (capPre e0) (fun _ => [compTok]) (fun q => [capTok q]) ps

theorem tokens_capPorts : ∀ ps : List (ℕ × Bool), (Cat.capPorts ws ps).tokens = capPortsT (Cat.emptyAddr ws) ps
  | [] => rfl
  | [p] => rfl
  | p :: q :: ps => by
      rw [PlusCatalogue.capPorts, CExpr.tokens, CExpr.tokens, CExpr.tokens, CExpr.tokens,
        tokens_capPorts (q :: ps), tokens_idPorts, tokens_idPorts]
      simp [capPortsT, nestLastT, capPre]
      all_goals simp

/-- The token of a local tensor. -/
abbrev occTok (k : ℕ) : CToken := (0, k, (0, false), (0, false))

/-- The tokens of the crossing of a colour letter with a reversed list of ports from its right. -/
def PlusCatalogue.crossLeftRevT (s c : Bool) : List (ℕ × Bool) → List CToken :=
  nestT (fun q rest => idPortsT (Cat.emptyAddr ws) rest.reverse ++ (Cat.crossLeft1 ws s c q).tokens ++ [tensTok])
    (fun q => [idTok q, tensTok, compTok]) [idTok (Cat.colourPort ws s c)]

theorem tokens_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool),
    (Cat.crossLeftRev ws s c ps).tokens = Cat.crossLeftRevT ws s c ps
  | [] => rfl
  | q :: rest => by
      rw [PlusCatalogue.crossLeftRev, CExpr.tokens, CExpr.tokens, CExpr.tokens, tokens_idPorts,
        tokens_crossLeftRev s c rest]
      simp [PlusCatalogue.crossLeftRevT, nestT, CExpr.tokens]

/-- The tokens of the crossing of a colour letter with a list of ports from its right. -/
def PlusCatalogue.crossLeftT (s c : Bool) (ps : List (ℕ × Bool)) : List CToken :=
  Cat.crossLeftRevT ws s c ps.reverse

theorem tokens_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) :
    (Cat.crossLeft ws s c ps).tokens = Cat.crossLeftT ws s c ps :=
  tokens_crossLeftRev Cat ws s c ps.reverse

/-- The tokens of the crossing of a colour letter with a list of ports from its left. -/
def PlusCatalogue.crossRightT (s c : Bool) : List (ℕ × Bool) → List CToken :=
  nestT (fun p ps => (Cat.crossRight1 ws s c p).tokens ++ (idPortsT (Cat.emptyAddr ws) ps ++ [tensTok, idTok p]))
    (fun _ => [tensTok, compTok]) [idTok (Cat.colourPort ws s c)]

theorem tokens_crossRight (s c : Bool) : ∀ ps : List (ℕ × Bool),
    (Cat.crossRight ws s c ps).tokens = Cat.crossRightT ws s c ps
  | [] => rfl
  | p :: rest => by
      rw [PlusCatalogue.crossRight, CExpr.tokens, CExpr.tokens, CExpr.tokens, tokens_idPorts,
        tokens_crossRight s c rest]
      simp [PlusCatalogue.crossRightT, nestT, CExpr.tokens]

/-! ## Local tensors with their legs -/

variable (lt : ℕ → Letter → List CToken)

/-- The tokens of the legs of a word from the leg `offset` on. -/
def readsAtT (e0 : ℕ) (offset : ℕ) (u : Word) : List CToken :=
  ((List.range u.length).zip u).flatMap (fun p => lt (offset + p.1) p.2) ++ idTok (e0, false) ::
    List.replicate u.length tensTok

theorem readsAtT_cons (e0 offset : ℕ) (a : Letter) (u : Word) :
    readsAtT lt e0 offset (a :: u) = lt offset a ++ readsAtT lt e0 (offset + 1) u ++ [tensTok] := by
  unfold readsAtT
  rw [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons, List.zip_map_left, List.flatMap_cons,
    List.flatMap_map]
  simp only [Nat.add_zero, List.replicate_succ', List.append_assoc, List.cons_append]
  congr 2
  apply List.flatMap_congr
  intro x _
  simp [Nat.add_comm, Nat.add_left_comm]

theorem tokens_readsAt (lg : ℕ → Letter → CExpr P.R.signature) : ∀ (offset : ℕ) (u : Word),
    (Cat.readsAt ws lg offset u).tokens = readsAtT (fun o a => (lg o a).tokens) (Cat.emptyAddr ws) offset u
  | _, [] => rfl
  | offset, a :: u => by
      rw [PlusCatalogue.readsAt, CExpr.tokens, tokens_readsAt lg (offset + 1) u, readsAtT_cons]

/-- The tokens of a local tensor with its legs. -/
def wrapOccT (e0 : ℕ) (k : ℕ) (u v : Word) : List CToken :=
  readsAtT lt e0 0 u ++ occTok k :: (readsAtT lt e0 u.length v ++ [compTok, compTok])

theorem tokens_wrapOcc (lg : ℕ → Letter → CExpr P.R.signature) (k : Fin P.R.signature.coupons) (u v : Word) :
    (Cat.wrapOcc ws lg k u v).tokens = wrapOccT (fun o a => (lg o a).tokens) (Cat.emptyAddr ws) k.val u v := by
  simp [PlusCatalogue.wrapOcc, CExpr.tokens, tokens_readsAt, wrapOccT]

/-- **The tokens of a local tensor whose outputs start runs, with its legs.** -/
theorem tokens_occSelAt (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ)
    (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    (Cat.occSelAt ws leg i j k u v).map CExpr.tokens =
      (k.map Fin.val).map fun kk => wrapOccT (fun o a => (leg i j o a).tokens) (Cat.emptyAddr ws) kk u v := by
  cases k <;> simp [PlusCatalogue.occSelAt, PlusCatalogue.occAt, tokens_wrapOcc]

/-! ## The expansion of a node as a template over the earlier nodes -/

/-- A segment of a template: fixed tokens, or the tokens of the expansion of an earlier node. -/
abbrev Seg := List CToken ⊕ ℕ

/-- **The tokens of a template** over the tokens of the earlier nodes: the segments in order, `none` when the
template or one of the nodes it reads has no expansion. -/
def assemble (tm : Option (List Seg)) (envT : ℕ → Option (List CToken)) : Option (List CToken) :=
  tm.bind fun segs => (segs.mapM fun g => match g with
    | Sum.inl t => some t
    | Sum.inr a => envT a).map List.flatten

/-! ## The sides of a rotation of a map -/

/-- **Whether a side of a rotation is the transport past the ports `D`** (`sideCore`), not the given expression. -/
def PlusCatalogue.sideIsCore (D : List (ℕ × Bool)) (wires tgtWires : List Item) : Bool :=
  match wires, tgtWires with
  | [], [] => true
  | [.wire a], [.wire b] =>
      match Cat.wl a with
      | [(N, true)] =>
          decide ((Cat.inclusion (Cat.side a) a).isSome ∧
              Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
              Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
              Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)])
      | [(M, false)] => decide (Cat.bank M ∧ Cat.wl b = [(Cat.trF ws (dualPorts D) M, false)])
      | _ => false
  | _, _ => false

/-- A side is the transport past the ports `D`, or the given expression. -/
theorem sideCore_cases (D : List (ℕ × Bool)) (wires tgtWires : List Item) (x : CExpr P.R.signature) :
    (Cat.sideIsCore ws D wires tgtWires = true ∧ ∀ y, Cat.sideCore ws D wires tgtWires x =
      Cat.sideCore ws D wires tgtWires y) ∨
    (Cat.sideIsCore ws D wires tgtWires = false ∧ Cat.sideCore ws D wires tgtWires x = x) := by
  rcases wires with _ | ⟨it, _ | ⟨it', rest⟩⟩ <;> rcases tgtWires with _ | ⟨jt, _ | ⟨jt', rest'⟩⟩ <;>
    (try cases it) <;> (try cases jt) <;> simp [PlusCatalogue.sideIsCore, PlusCatalogue.sideCore]
  rename_i a b
  rcases hw : Cat.wl a with _ | ⟨⟨N, _ | _⟩, _ | ⟨_, _⟩⟩ <;> simp
  · by_cases hc : Cat.bank N ∧ Cat.wl b = [(Cat.trF ws (dualPorts D) N, false)]
    · exact Or.inl ⟨hc, fun y => by simp [hc]⟩
    · exact Or.inr ⟨fun h1 h2 => hc ⟨h1, h2⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  · by_cases hc : (Cat.inclusion (Cat.side a) a).isSome = true ∧
        Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
        Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
        Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)]
    · exact Or.inl ⟨hc, fun y => by simp [hc]⟩
    · exact Or.inr ⟨fun h1 h2 h3 h4 => hc ⟨h1, h2, h3, h4⟩, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc⟩

/-- A side that is the transport past the ports does not depend on the given expression. -/
theorem sideCore_of_isCore {D : List (ℕ × Bool)} {wires tgtWires : List Item}
    (h : Cat.sideIsCore ws D wires tgtWires = true) (x y : CExpr P.R.signature) :
    Cat.sideCore ws D wires tgtWires x = Cat.sideCore ws D wires tgtWires y := by
  rcases sideCore_cases Cat ws D wires tgtWires x with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact h2 y
  · rw [h] at h1; cases h1

/-- A side that is not the transport past the ports is the given expression. -/
theorem sideCore_of_not_isCore {D : List (ℕ × Bool)} {wires tgtWires : List Item}
    (h : Cat.sideIsCore ws D wires tgtWires = false) (x : CExpr P.R.signature) :
    Cat.sideCore ws D wires tgtWires x = x := by
  rcases sideCore_cases Cat ws D wires tgtWires x with ⟨h1, -⟩ | ⟨-, h2⟩
  · rw [h] at h1; cases h1
  · exact h2

/-- **The segment of a side of a rotation**: the tokens of the transport past the ports `D`, or the node `t` of the
given expression. -/
def PlusCatalogue.sideSeg (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (t : ℕ) :
    List CToken ⊕ ℕ :=
  if ok && Cat.sideIsCore ws D wires tgtWires then
    .inl (Cat.sideCore ws D wires tgtWires (.identity (0, false))).tokens
  else .inr t

/-- **The segment of a side of a rotation** is the tokens of the side, or the node of the given expression where
the side is that expression. -/
theorem sideSeg_cases (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (t : ℕ)
    (x : CExpr P.R.signature) :
    Cat.sideSeg ws D ok wires tgtWires t = .inl (Cat.sideE ws D ok wires tgtWires x).tokens ∨
      (Cat.sideSeg ws D ok wires tgtWires t = .inr t ∧ Cat.sideE ws D ok wires tgtWires x = x) := by
  unfold PlusCatalogue.sideSeg PlusCatalogue.sideE
  cases ok
  · simp
  · cases hc : Cat.sideIsCore ws D wires tgtWires
    · simp [sideCore_of_not_isCore Cat ws hc]
    · simp [sideCore_of_isCore Cat ws hc x (.identity (0, false))]

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

/-- **The template of a node of the expressions**: the nodes that read earlier nodes are their tokens around those
of the earlier nodes; every other node is its expansion. -/
def PlusCatalogue.nodeTemplate (legs : ℕ → Option (List Item × List Item)) (i : ℕ) (e : ENode) :
    Option (List Seg) :=
  match e with
  | .juxt a b => some [.inr a, .inr b, .inl [tensTok]]
  | .mtensor a b => some [.inr a, .inr b, .inl [tensTok]]
  | .placeCup p a n => (legs a).bind fun la => (splitItems ws n la.2).map fun c =>
      [.inr a, .inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.1) ++ cupTok (Cat.flatAddr ws p, false) ::
        (idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.2) ++ [tensTok, tensTok, compTok]))]
  | .rotate a n => (legs a).bind fun la => (splitItems ws n la.2).map fun c =>
      [.inl (cupPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws c.1)) ++
          idPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws c.1))), .inr a,
        .inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.1) ++ [tensTok, tensTok] ++
          capPortsT (Cat.emptyAddr ws) (Cat.ports ws c.1) ++
          idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.2 ++ Cat.ports ws c.1) ++ [tensTok, compTok, compTok])]
  | .close a n p => (legs a).bind fun la => (splitItems ws n la.2).bind fun c =>
      (splitItems ws (2 * (ws.word p).length) c.2).map fun d =>
        [.inr a, .inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.1) ++ capTok (Cat.flatAddr ws p, true) ::
          (idPortsT (Cat.emptyAddr ws) (Cat.ports ws d.2) ++ [tensTok, tensTok, compTok]))]
  | .apply m a => some [.inr a, .inr m, .inl [compTok]]
  | .mcomp a b => some [.inr a, .inr b, .inl [compTok]]
  | .scalar _ a => some [.inr a]
  | .bend a n => (legs a).bind fun la => (splitItems ws n la.1).map fun c =>
      [.inl (cupPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws c.1)) ++
          idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.2) ++ [tensTok] ++
          idPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws c.1))), .inr a, .inl [tensTok, compTok]]
  | .fixed t s g => (Cat.nodePlus ws leg K legs (fun _ => none) i (.fixed t s g)).map fun x => [.inl x.tokens]
  | .cup p => (Cat.nodePlus ws leg K legs (fun _ => none) i (.cup p)).map fun x => [.inl x.tokens]
  | .fixedMap t s g => (Cat.nodePlus ws leg K legs (fun _ => none) i (.fixedMap t s g)).map fun x => [.inl x.tokens]
  | .transport p w inv => (Cat.nodePlus ws leg K legs (fun _ => none) i (.transport p w inv)).map fun x => [.inl x.tokens]
  | .detached t w => (Cat.nodePlus ws leg K legs (fun _ => none) i (.detached t w)).map fun x => [.inl x.tokens]
  | .ident p => (Cat.nodePlus ws leg K legs (fun _ => none) i (.ident p)).map fun x => [.inl x.tokens]
  | .rotMap tR tL j k => (legs tR).bind fun lR => (legs tL).bind fun lL => (legs j).bind fun lJ =>
      (splitItems ws k lJ.2).bind fun cJ =>
        (splitItems ws ((itemsWord ws lR.1).length - k) lR.1).bind fun cR =>
          (splitItems ws ((itemsWord ws lL.1).length - k) lL.1).bind fun cL =>
            (splitItems ws k lL.2).bind fun cLt => (splitItems ws k lR.2).map fun cRt =>
              [.inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws (cR.1 ++ cL.1)) ++
                  cupPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws cJ.1)) ++ [tensTok] ++
                  idPortsT (Cat.emptyAddr ws) (Cat.ports ws cR.1)),
                Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 tL,
                .inl [tensTok],
                Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 tR,
                .inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws cLt.2) ++ [tensTok, compTok] ++
                  idPortsT (Cat.emptyAddr ws) (Cat.ports ws cJ.1) ++ [tensTok] ++
                  idPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws cJ.1))), .inr j,
                .inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws cJ.1) ++ [tensTok, tensTok] ++
                  capPortsT (Cat.emptyAddr ws) (Cat.ports ws cJ.1) ++
                  idPortsT (Cat.emptyAddr ws) (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1) ++
                  [tensTok, compTok, compTok, compTok])]

/-- The tokens of the expansion of a node other than a rotation of a map are its template over the tokens of the
earlier nodes. -/
theorem tokens_nodePlus_eq (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (i : ℕ) (e : ENode) (he : ∀ tR tL j k, e ≠ .rotMap tR tL j k) :
    (Cat.nodePlus ws leg K legs env i e).map CExpr.tokens =
      assemble (Cat.nodeTemplate ws leg K legs i e) (fun j => (env j).map CExpr.tokens) := by
  cases e with
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate, assemble]
      cases h1 : env a <;> cases h2 : env b <;> simp [h1, h2, CExpr.tokens]
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate, assemble]
      cases h1 : env a <;> cases h2 : env b <;> simp [h1, h2, CExpr.tokens]
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate, assemble]
      cases h1 : env a <;> cases h2 : env m <;> simp [h1, h2, CExpr.tokens]
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate, assemble]
      cases h1 : env a <;> cases h2 : env b <;> simp [h1, h2, CExpr.tokens]
  | scalar c a =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate, assemble]
      cases h1 : env a <;> simp [h1]
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate, assemble]
      cases h1 : env a <;> cases h2 : legs a <;> simp only [h1, h2, Option.bind_none, Option.map_none, Option.bind_some]
      all_goals (cases h3 : splitItems ws n _ <;> simp [h1, h3, CExpr.tokens, tokens_idPorts])
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate, assemble]
      cases h1 : env a <;> cases h2 : legs a <;> simp only [h1, h2, Option.bind_none, Option.map_none, Option.bind_some]
      all_goals (cases h3 : splitItems ws n _ <;> simp [h1, h3, CExpr.tokens, tokens_idPorts, tokens_cupPorts, tokens_capPorts])
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate, assemble]
      cases h1 : env a <;> cases h2 : legs a <;> simp only [h1, h2, Option.bind_none, Option.map_none, Option.bind_some]
      all_goals (cases h3 : splitItems ws n _ <;> simp only [h3, Option.bind_none, Option.map_none, Option.bind_some])
      all_goals (rename_i c; cases h4 : splitItems ws (2 * (ws.word p).length) c.2 <;> simp [h1, h4, CExpr.tokens, tokens_idPorts])
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate, assemble]
      cases h1 : env a <;> cases h2 : legs a <;> simp only [h1, h2, Option.bind_none, Option.map_none, Option.bind_some]
      all_goals (cases h3 : splitItems ws n _ <;> simp [h1, h3, CExpr.tokens, tokens_idPorts, tokens_cupPorts])
  | fixed t s g =>
      simp only [PlusCatalogue.nodeTemplate, assemble]
      cases h : Cat.nodePlus ws leg K legs (fun _ => none) i (.fixed t s g) <;> simp_all [PlusCatalogue.nodePlus]
  | fixedMap t s g =>
      simp only [PlusCatalogue.nodeTemplate, assemble]
      cases h : Cat.nodePlus ws leg K legs (fun _ => none) i (.fixedMap t s g) <;> simp_all [PlusCatalogue.nodePlus]
  | cup p => simp [PlusCatalogue.nodeTemplate, PlusCatalogue.nodePlus, assemble]
  | transport p w inv =>
      simp only [PlusCatalogue.nodeTemplate, assemble]
      have : Cat.nodePlus ws leg K legs env i (.transport p w inv) =
          Cat.nodePlus ws leg K legs (fun _ => none) i (.transport p w inv) := rfl
      rw [this]
      cases Cat.nodePlus ws leg K legs (fun _ => none) i (.transport p w inv) <;> simp
  | ident p => simp [PlusCatalogue.nodeTemplate, PlusCatalogue.nodePlus, assemble]
  | rotMap tR tL j k => exact absurd rfl (he tR tL j k)
  | detached t w =>
      simp only [PlusCatalogue.nodeTemplate, assemble]
      have : Cat.nodePlus ws leg K legs env i (.detached t w) =
          Cat.nodePlus ws leg K legs (fun _ => none) i (.detached t w) := rfl
      rw [this]
      cases Cat.nodePlus ws leg K legs (fun _ => none) i (.detached t w) <;> simp

/-- **The tokens of an expanded rotation of a map are its template over the tokens of the earlier nodes.** -/
theorem tokens_nodePlus_rotMap (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature)) (i tR tL j k : ℕ) (x : CExpr P.R.signature)
    (h : Cat.nodePlus ws leg K legs env i (.rotMap tR tL j k) = some x) :
    assemble (Cat.nodeTemplate ws leg K legs i (.rotMap tR tL j k)) (fun j => (env j).map CExpr.tokens) =
      some x.tokens := by
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xR, h1, xL, h2, xJ, h3, lR, h4, lL, h5, lJ, h6, cJ, s1, cR, s2, cL, s3, cLt, s4, cRt, s5, rfl⟩ := h
  simp only [PlusCatalogue.nodeTemplate, assemble, h4, h5, h6, s1, s2, s3, s4, s5, Option.bind_some,
    Option.map_some]
  rcases sideSeg_cases Cat ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 tL xL with
    eL | ⟨eL, fL⟩ <;>
  rcases sideSeg_cases Cat ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 tR xR with
    eR | ⟨eR, fR⟩ <;>
  rw [eL, eR] <;>
  simp [h1, h2, h3, CExpr.tokens, tokens_idPorts, tokens_cupPorts, tokens_capPorts, *]

/-- A map into options that succeeds succeeds in the same way for any map that agrees with it where it is
defined. -/
theorem mapM_agree {α β : Type} (F G : α → Option β) : ∀ (l : List α) (ts : List β), l.mapM F = some ts →
    (∀ a ∈ l, (F a).isSome → G a = F a) → l.mapM G = some ts
  | [], _, h, _ => h
  | a :: l, ts, h, hfg => by
      rw [List.mapM_cons] at h ⊢
      cases hFa : F a with
      | none => rw [hFa] at h; simp at h
      | some b =>
        rw [hFa] at h
        rw [hfg a (by simp) (by rw [hFa]; rfl), hFa]
        cases hl : l.mapM F with
        | none => rw [hl] at h; simp at h
        | some bs =>
          rw [hl] at h
          rw [mapM_agree F G l bs hl (fun x hx => hfg x (by simp [hx]))]
          exact h

/-- A template that assembles over some tokens of the earlier nodes assembles in the same way over any tokens that
agree with them where they are defined. -/
theorem assemble_agree {tm : Option (List Seg)} {f g : ℕ → Option (List CToken)} {t : List CToken}
    (h : assemble tm f = some t) (hfg : ∀ a, (f a).isSome → g a = f a) : assemble tm g = some t := by
  cases tm with
  | none => simp [assemble] at h
  | some segs =>
      simp only [assemble, Option.bind_some, Option.map_eq_some_iff] at h ⊢
      obtain ⟨ts, hts, rfl⟩ := h
      exact ⟨ts, mapM_agree _ _ segs ts hts (fun g0 _ hg => by
        cases g0 with
        | inl => rfl
        | inr a => exact hfg a hg), rfl⟩

/-- **The tokens of the expansion of a node are its template over the tokens of the earlier nodes**, where the node
has an expansion. -/
theorem tokens_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (envT : ℕ → Option (List CToken)) (henv : ∀ j y, env j = some y → envT j = some y.tokens)
    (i : ℕ) (e : ENode) (x : CExpr P.R.signature) (h : Cat.nodePlus ws leg K legs env i e = some x) :
    assemble (Cat.nodeTemplate ws leg K legs i e) envT = some x.tokens := by
  have h0 : assemble (Cat.nodeTemplate ws leg K legs i e) (fun j => (env j).map CExpr.tokens) = some x.tokens := by
    by_cases hr : ∃ tR tL j k, e = .rotMap tR tL j k
    · obtain ⟨tR, tL, j, k, rfl⟩ := hr
      exact tokens_nodePlus_rotMap Cat ws leg K legs env i tR tL j k x h
    · simp only [not_exists] at hr
      rw [← tokens_nodePlus_eq Cat ws leg K legs env i e hr, h]; rfl
  refine assemble_agree h0 fun a ha => ?_
  cases hea : env a with
  | none => simp [hea] at ha
  | some y => simp [henv a y hea]

/-- The tokens of the expansions of all nodes of an expression list, by their templates. -/
def plusFromT (tmOf : ℕ → ENode → Option (List Seg)) :
    ℕ → List (Option (List CToken)) → List ENode → List (Option (List CToken))
  | _, acc, [] => acc
  | i, acc, e :: rest => plusFromT tmOf (i + 1) (acc ++ [assemble (tmOf i e) (fun j => acc.getD j none)]) rest

theorem getD_map_none {α β : Type} (f : α → β) (acc : List (Option α)) (j : ℕ) :
    (acc.map (Option.map f)).getD j none = (acc.getD j none).map f := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases acc[j]? <;> rfl

/-- **The tokens of the expansions of all nodes are those of their templates**, at every node that has an
expansion. -/
theorem tokens_plusFrom (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (accT : List (Option (List CToken))) (es : List ENode),
    accT.length = acc.length → (∀ j y, acc.getD j none = some y → accT.getD j none = some y.tokens) →
    ∀ j y, (Cat.plusFrom ws leg K legs i acc es).getD j none = some y →
      (plusFromT (Cat.nodeTemplate ws leg K legs) i accT es).getD j none = some y.tokens
  | _, _, _, [], _, hacc => hacc
  | i, acc, accT, e :: rest, hlen, hacc => by
      rw [PlusCatalogue.plusFrom, plusFromT]
      refine tokens_plusFrom legs (i + 1) _ _ rest (by simp [hlen]) ?_
      intro j y hj
      by_cases hjl : j < acc.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl, ← List.getD_eq_getElem?_getD] at hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        exact hacc j y hj
      · by_cases hje : j = acc.length
        · subst hje
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)] at hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
          simp only [Nat.sub_self, List.getElem?_singleton, Option.getD_some] at hj ⊢
          exact tokens_nodePlus Cat ws leg K legs _ _ (fun j' y' h' => hacc j' y' h') i e y hj
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hj
          simp at hj

/-- **The tokens of the expansion `D⁺` of a record**, where the content of its plane has an expansion. -/
theorem tokens_plusWithG (r : Record)
    (hs : ((Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome) :
    (Record.plusWithG Cat leg K r).2.tokens =
      ((plusFromT (Cat.nodeTemplate r.program leg K (r.exprLegs K)) 0 [] r.exprs).getD r.rootNode none).getD
        [idTok (Cat.emptyAddr r.program, false)] := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  rw [tokens_plusFrom Cat r.program leg K (r.exprLegs K) 0 [] [] r.exprs rfl (by simp) r.rootNode y hy]
  unfold Record.plusWithG
  rw [hy]; rfl

end SymPlGH.Paper.Section14Record
