module

public import SymPlGH.Paper.Section14PlusDiscFamilyTokens

/-!
# The symbolic parts of the nodes that build on earlier discs by fixed constructions (Lemma 14.36)

The strings of the symbolic parts are ports: the string of a node `p` of the program of the record is the port of its
flattened node (`sNodeW`), the letters of a list of items are its ports (`Cat.ports`), the dual of a string is the
reversed list of the flipped ports (`sDualW`). The symbolic parts of a local tensor, of a cup, of an identity, of
juxtapositions and tensor products, of a rotation, of a closing, of an application and of a bending spell the parts
of the node (`sLocalParts_rel`, …), with the symbolic kinds `sKinds` for the sources of composites.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Symbolic strings -/

/-- **The port of the flattened node `q` of the program of a record**, read forwards or as its dual (`b`); the empty
node past the end of the program. -/
def sNodePort (q : ℕ) (b : Bool) : SItem := if q < ws.length then (Cat.flatAddr ws q, b) else (Cat.emptyAddr ws, false)

/-- The symbolic string of the flattened node `p` of the program of a record. -/
def sNodeW (p : ℕ) : List SItem := [sNodePort Cat ws p false]

/-- The symbolic string of the flattened word of a list of nodes. -/
def sLegW (s : List ℕ) : List SItem := s.map fun q => sNodePort Cat ws q false

/-- **The dual of a symbolic string**: the ports reversed and flipped. -/
def sDualW (w : List SItem) : List SItem := WordNode.dualWord w

variable {Cat ws}

theorem spellW_append (a b : List SItem) : spellW Cat ws (a ++ b) = spellW Cat ws a ++ spellW Cat ws b := by
  simp [spellW]

theorem spellW_cons (q : SItem) (b : List SItem) :
    spellW Cat ws (q :: b) = portWordAt (Cat.plusProgram ws) q ++ spellW Cat ws b := by
  simp [spellW, spellItem]

theorem word_ge_length {q : ℕ} (hq : ws.length ≤ q) : ws.word q = [] := by
  simp only [WordProgram.word]
  rw [List.getD_eq_default]
  rw [WordProgram.reads_length]; exact hq

/-- **The port of a flattened node spells the flattened word of the node**, or of its dual. -/
theorem portWordAt_sNodePort (q : ℕ) (b : Bool) :
    portWordAt (Cat.plusProgram ws) (sNodePort Cat ws q b) = oflat Cat ws q b := by
  by_cases hq : q < ws.length
  · simp only [sNodePort, hq, if_true]
    cases b <;> simp [oflat, portWordAt, Cat.word_flatAddr ws q hq, PlusCatalogue.flatW]
  · have h0 := word_ge_length (ws := ws) (Nat.le_of_not_lt hq)
    simp only [sNodePort, hq, if_false]
    cases b <;> simp [oflat, portWordAt, Cat.word_emptyAddr ws, h0, PlusCatalogue.flatW, WordNode.dualWord]

theorem spellW_nodeW (p : ℕ) : spellW Cat ws (sNodeW Cat ws p) = Cat.flatW (ws.word p) := by
  have := portWordAt_sNodePort (Cat := Cat) (ws := ws) p false
  simp only [oflat, Bool.false_eq_true, ↓reduceIte] at this
  simp [spellW, spellItem, sNodeW, this]

theorem spellW_legW (s : List ℕ) : spellW Cat ws (sLegW Cat ws s) = Cat.flatW (legWord ws s) := by
  induction s with
  | nil => rfl
  | cons q s ih =>
      simp only [sLegW, List.map_cons, spellW_cons] at ih ⊢
      rw [ih]
      have := portWordAt_sNodePort (Cat := Cat) (ws := ws) q false
      simp only [oflat, Bool.false_eq_true, ↓reduceIte] at this
      simp [this, PlusCatalogue.flatW, legWord]

theorem spellW_ports (c : List Item) : spellW Cat ws (Cat.ports ws c) = discLetters Cat ws c := rfl

theorem sPortWordAt_flip (q : SItem) :
    portWordAt (Cat.plusProgram ws) (q.1, !q.2) = WordNode.dualWord (portWordAt (Cat.plusProgram ws) q) := by
  obtain ⟨a, b⟩ := q
  cases b <;> simp [portWordAt, SymPlGH.Record.Direct.dualWord_dualWord]

theorem spellW_dualW (w : List SItem) : spellW Cat ws (sDualW w) = WordNode.dualWord (spellW Cat ws w) := by
  induction w with
  | nil => rfl
  | cons q w ih =>
      rw [spellW_cons, WordNode.dualWord_append, ← ih]
      simp only [sDualW, WordNode.dualWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
      rw [spellW_append]
      congr 1
      simp only [spellW, List.flatMap_cons, List.flatMap_nil, List.append_nil, spellItem]
      exact sPortWordAt_flip q

/-! ## Symbolic kinds, sources and constructions -/

variable (Cat ws)

/-- The symbolic part of the cup of a string. -/
def sCupPiece (X : List SItem) : SPiece P := ⟨.bend, none, [], X ++ sDualW X⟩

/-- **The kinds of the symbolic parts.** -/
def sKinds : Kinds SItem (SPiece P) where
  src := SPiece.src
  tgt := SPiece.tgt
  dual q := (q.1, !q.2)
  colour _ := False
  isLocal p := p.kind = .local
  isCrossing p := p.kind = .crossing
  isPairing p := p.kind = .pairing
  cup X := sCupPiece X
  src_cup _ := rfl
  tgt_cup X := by simp [sCupPiece, sDualW, WordNode.dualWord, List.map_reverse]

variable {Cat ws}

/-- **The symbolic cup of a string spells the cup of the spelled string**, in a local tensor in a port. -/
theorem localRep_cup (X : List SItem) :
    LocalRep Cat ws (sCupPiece X) ((plusKinds Cat ws).cup (spellW Cat ws X)) := by
  refine ⟨⟨rfl, rfl, ?_, fun e he => by simp [sCupPiece] at he, fun _ => .bend X⟩, fun h => by simp [sCupPiece] at h,
    fun _ => ⟨_, rfl⟩⟩
  simp [sCupPiece, plusKinds, spellW_append, spellW_dualW]

variable {RL : SPiece P → Piece P → Prop}

/-- **The sources of related composites are spelled.** -/
theorem src_rel (hRL : ∀ a a', RL a a' → PieceRep Cat ws a a') : ∀ {l : STerm P} {l' : Term Letter (Piece P)},
    TermRel (spellW Cat ws) RL l l' → spellW Cat ws (l.src (sKinds (P := P))) = l'.src (plusKinds Cat ws)
  | .atom a, .atom a', h => (hRL a a' h).2.1
  | .ident _, .ident _, h => h
  | .comp f g, .comp f' g', h => by simp only [Term.src]; exact src_rel hRL h.1
  | .tensor f g, .tensor f' g', h => by
      simp only [Term.src]; rw [spellW_append, src_rel hRL h.1, src_rel hRL h.2]
  | .atom _, .ident _, h => h.elim
  | .atom _, .comp _ _, h => h.elim
  | .atom _, .tensor _ _, h => h.elim
  | .ident _, .atom _, h => h.elim
  | .ident _, .comp _ _, h => h.elim
  | .ident _, .tensor _ _, h => h.elim
  | .comp _ _, .atom _, h => h.elim
  | .comp _ _, .ident _, h => h.elim
  | .comp _ _, .tensor _ _, h => h.elim
  | .tensor _ _, .atom _, h => h.elim
  | .tensor _ _, .ident _, h => h.elim
  | .tensor _ _, .comp _ _, h => h.elim

/-- **Related composites have the same number of parts.** -/
theorem atoms_rel {R : SPiece P → Piece P → Prop} : ∀ {l : STerm P} {l' : Term Letter (Piece P)},
    TermRel (spellW Cat ws) R l l' → l.atoms = l'.atoms
  | .atom _, .atom _, _ => rfl
  | .ident _, .ident _, _ => rfl
  | .comp f g, .comp f' g', h => by simp only [Term.atoms]; rw [atoms_rel h.1, atoms_rel h.2]
  | .tensor f g, .tensor f' g', h => by simp only [Term.atoms]; rw [atoms_rel h.1, atoms_rel h.2]
  | .atom _, .ident _, h => h.elim
  | .atom _, .comp _ _, h => h.elim
  | .atom _, .tensor _ _, h => h.elim
  | .ident _, .atom _, h => h.elim
  | .ident _, .comp _ _, h => h.elim
  | .ident _, .tensor _ _, h => h.elim
  | .comp _ _, .atom _, h => h.elim
  | .comp _ _, .ident _, h => h.elim
  | .comp _ _, .tensor _ _, h => h.elim
  | .tensor _ _, .atom _, h => h.elim
  | .tensor _ _, .ident _, h => h.elim
  | .tensor _ _, .comp _ _, h => h.elim

/-- Abbreviation: related constructions (C1). -/
abbrev BRel (Cat : PlusCatalogue P) (ws : WordProgram) : SBody P → Body Letter (Piece P) → Prop :=
  BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws)

/-- **Constructions (C1) followed by constructions, related.** -/
theorem bodyRel_append {b₂ : SBody P} {b₂' : Body Letter (Piece P)} (h₂ : BRel Cat ws b₂ b₂') :
    ∀ {b₁ : SBody P} {b₁' : Body Letter (Piece P)}, BRel Cat ws b₁ b₁' → BRel Cat ws (b₁.append b₂) (b₁'.append b₂')
  | .nil, .nil, _ => h₂
  | .disc _ r, .disc _ r', h => ⟨h.1, bodyRel_append h₂ (b₁ := r) (b₁' := r') h.2⟩
  | .leg _ r, .leg _ r', h => ⟨h.1, bodyRel_append h₂ (b₁ := r) (b₁' := r') h.2⟩
  | .nil, .disc _ _, h => h.elim
  | .nil, .leg _ _, h => h.elim
  | .disc _ _, .nil, h => h.elim
  | .disc _ _, .leg _ _, h => h.elim
  | .leg _ _, .nil, h => h.elim
  | .leg _ _, .disc _ _, h => h.elim

/-! ## The symbolic parts of the nodes -/

variable (Cat ws)

/-- **The symbolic parts of a local tensor**, (C1) with `m = 0`, its legs in the front. -/
def sLocalParts (x : CExpr P.R.signature) (U V : List SItem) : SNodeParts P :=
  let a : SPiece P := ⟨.local, some x, U, V⟩
  ⟨some (.local U (some (.atom a)) (.leg V .nil)), some (.disc (.local U (some (.atom a)) (.leg V .nil)) .nil),
    some (.atom a)⟩

/-- The symbolic parts of a disc that is no local tensor in a port. -/
def sDiscParts (d : SDisc P) : SNodeParts P := ⟨some d, some (.disc d .nil), none⟩

/-- **The symbolic wraps by the duals of the factors of a list of items**, from the innermost outwards. -/
def sWrapItems : SDisc P → List Item → SDisc P
  | Δ, [] => Δ
  | Δ, it :: rest =>
      sWrapItems (.wrap [] (sDualW (Cat.ports ws [it])) (.ident (sDualW (Cat.ports ws [it]))) Δ) rest

/-- **A symbolic composite**, the local tensor of the first in its port followed by the discs and legs of the
second (C1). -/
def sCompParts (na nm : SNodeParts P) : SNodeParts P :=
  match na.port, nm.body with
  | some l, some b => if 0 < l.atoms then sDiscParts (.local (l.src (sKinds (P := P))) (some l) b) else sNone
  | _, _ => sNone

variable {Cat ws}

theorem localPiece_rep (x : CExpr P.R.signature) {U V : List SItem} {U' V' : Word} (hU : spellW Cat ws U = U')
    (hV : spellW Cat ws V = V') :
    LocalRep Cat ws ⟨.local, some x, U, V⟩ (localPiece x U' V') :=
  ⟨⟨rfl, hU, hV, fun _ he => (Option.some.inj he).symm, fun h => by cases h⟩, fun _ => rfl, fun h => (h rfl).elim⟩

theorem sLocalParts_rel (x : CExpr P.R.signature) {U V : List SItem} {U' V' : Word} (hU : spellW Cat ws U = U')
    (hV : spellW Cat ws V = V') : NPRel Cat ws (sLocalParts x U V) (localParts x U' V') := by
  have ha := localPiece_rep (Cat := Cat) (ws := ws) x hU hV
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hU, ha, hV, trivial⟩
  · exact ⟨⟨hU, ha, hV, trivial⟩, trivial⟩
  · exact ha

theorem sDiscParts_rel {d : SDisc P} {d' : Disc Letter (Piece P)} (h : DRel Cat ws d d') :
    NPRel Cat ws (sDiscParts d) (discParts d') :=
  ⟨h, ⟨h, trivial⟩, trivial⟩

theorem sWrapItems_rel : ∀ (l : List Item) {d : SDisc P} {d' : Disc Letter (Piece P)}, DRel Cat ws d d' →
    DRel Cat ws (sWrapItems Cat ws d l) (wrapItems Cat ws d' l)
  | [], _, _, h => h
  | it :: rest, _, _, h => by
      rw [sWrapItems, wrapItems]
      refine sWrapItems_rel rest ?_
      have hX : spellW Cat ws (sDualW (Cat.ports ws [it])) = WordNode.dualWord (discLetters Cat ws [it]) := by
        rw [spellW_dualW, spellW_ports]
      exact ⟨rfl, hX, hX, h⟩

theorem sCompParts_rel {na nm : SNodeParts P} {na' nm' : NodeParts P} (ha : NPRel Cat ws na na')
    (hm : NPRel Cat ws nm nm') : NPRel Cat ws (sCompParts na nm) (compParts Cat ws na' nm') := by
  have hp := ha.2.2
  have hb := hm.2.1
  unfold sCompParts compParts
  rcases hpa : na.port with _ | l <;> rcases hpa' : na'.port with _ | l' <;> rw [hpa, hpa'] at hp
  · exact ⟨trivial, trivial, trivial⟩
  · exact hp.elim
  · exact hp.elim
  rcases hba : nm.body with _ | b <;> rcases hba' : nm'.body with _ | b' <;> rw [hba, hba'] at hb
  · exact ⟨trivial, trivial, trivial⟩
  · exact hb.elim
  · exact hb.elim
  simp only
  rw [atoms_rel hp]
  split_ifs
  · refine sDiscParts_rel ⟨src_rel (fun a a' h => h.1) hp, hp, hb⟩
  · exact ⟨trivial, trivial, trivial⟩

/-! ## Optional values -/

theorem optRel_cases {α β : Type} {R : α → β → Prop} : ∀ {o : Option α} {o' : Option β}, SOptRel R o o' →
    (o = none ∧ o' = none) ∨ ∃ x x', o = some x ∧ o' = some x' ∧ R x x'
  | none, none, _ => Or.inl ⟨rfl, rfl⟩
  | some x, some x', h => Or.inr ⟨x, x', rfl, rfl, h⟩
  | none, some _, h => h.elim
  | some _, none, h => h.elim

theorem optRel_bind_map {α β γ δ ε ζ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {T : ε → ζ → Prop}
    {a : Option α} {a' : Option β} {b : Option γ} {b' : Option δ} (f : α → γ → ε) (g : β → δ → ζ)
    (ha : SOptRel R a a') (hb : SOptRel S b b') (hfg : ∀ x x' y y', R x x' → S y y' → T (f x y) (g x' y')) :
    SOptRel T (a.bind fun x => b.map (f x)) (a'.bind fun x' => b'.map (g x')) := by
  rcases optRel_cases ha with ⟨rfl, rfl⟩ | ⟨x, x', rfl, rfl, hx⟩
  · trivial
  rcases optRel_cases hb with ⟨rfl, rfl⟩ | ⟨y, y', rfl, rfl, hy⟩
  · trivial
  exact hfg x x' y y' hx hy

/-! ## The symbolic parts of the nodes of fixed constructions -/

section Kinds

variable (Cat ws) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item))

/-- The symbolic parts of a fixed tensor or map of the kit. -/
def sFixedParts (i t : ℕ) (s g : List ℕ) : SNodeParts P :=
  match Cat.occSelAt ws leg i 0 (Cat.fixed t (legWord ws s) (legWord ws g))
      (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)) with
  | some x => sLocalParts x (sLegW Cat ws s) (sLegW Cat ws g)
  | none => sNone

/-- The symbolic parts of the cup of a node. -/
def sCupParts (p : ℕ) : SNodeParts P :=
  ⟨some (.bend (sNodeW Cat ws p)), some (.disc (.bend (sNodeW Cat ws p)) .nil),
    some (.atom ((sKinds (P := P)).cup (sNodeW Cat ws p)))⟩

/-- The symbolic parts of the identity of a node. -/
def sIdentParts (p : ℕ) : SNodeParts P :=
  ⟨none, some (.leg (sNodeW Cat ws p) .nil), some (.ident (sNodeW Cat ws p))⟩

variable (senv : ℕ → SNodeParts P)

/-- The symbolic disc of a juxtaposition or a tensor product of two nodes. -/
def sJuxtDisc (a b : ℕ) : Option (SDisc P) :=
  (senv a).disc.bind fun da => (senv b).disc.map fun db =>
    .local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil))

/-- The symbolic construction of a juxtaposition or a tensor product of two nodes. -/
def sJuxtBody (a b : ℕ) : Option (SBody P) :=
  (senv a).body.bind fun ba => (senv b).body.map fun bb => ba.append bb

/-- The symbolic parts of a juxtaposition of two contents. -/
def sJuxtParts (a b : ℕ) : SNodeParts P := ⟨sJuxtDisc senv a b, sJuxtBody senv a b, none⟩

/-- The symbolic parts of a tensor product of two maps. -/
def sTensorParts (a b : ℕ) : SNodeParts P :=
  ⟨sJuxtDisc senv a b, sJuxtBody senv a b,
    (senv a).port.bind fun pa => (senv b).port.map fun pb => .tensor pa pb⟩

/-- The symbolic pairing of a rotation by the first items `c₁` of the target of a node. -/
def sRotPiece (c₁ : List Item) : SPiece P :=
  ⟨.pairing, none, sDualW (Cat.ports ws c₁) ++ Cat.ports ws c₁, []⟩

/-- **The symbolic parts of a rotation**: the wraps by the duals of the first items, then the pairing. -/
def sRotateParts (a k : ℕ) : SNodeParts P :=
  match (senv a).disc, (legs a).bind fun la => splitItems ws k la.2 with
  | some da, some c =>
      sDiscParts (.pairing (sWrapItems Cat ws da c.1) [] (sDualW (Cat.ports ws c.1))
        (Cat.ports ws c.2 ++ Cat.ports ws c.1) (sRotPiece Cat ws c.1))
  | _, _ => sNone

/-- The symbolic pairing of a closing by the node `p`. Its single cap distinguishes a closing from a rotation. -/
def sClosePiece (p : ℕ) : SPiece P :=
  ⟨.pairing, some (.cap (Cat.flatAddr ws p, true)), sNodeW Cat ws p ++ sDualW (sNodeW Cat ws p), []⟩

/-- **The symbolic parts of a closing.** -/
def sCloseParts (a n p : ℕ) : SNodeParts P :=
  match (senv a).disc, (legs a).bind fun la => (splitItems ws n la.2).bind fun c =>
      (splitItems ws (2 * (ws.word p).length) c.2).map fun d => (c, d) with
  | some da, some cd =>
      sDiscParts (.pairing da (Cat.ports ws cd.1.1) (sNodeW Cat ws p) (Cat.ports ws cd.2.2) (sClosePiece Cat ws p))
  | _, _ => sNone

/-- **The symbolic parts of a bending** of the first source letters of a map into the front. -/
def sBendParts (a n : ℕ) : SNodeParts P :=
  match (senv a).disc, (legs a).bind fun la => splitItems ws n la.1 with
  | some da, some c =>
      sDiscParts (.local (Cat.ports ws c.2)
        (some (.tensor (.atom ((sKinds (P := P)).cup (Cat.ports ws (dualItems c.1)))) (.ident (Cat.ports ws c.2))))
        (.leg (Cat.ports ws (dualItems c.1)) (.disc da .nil)))
  | _, _ => sNone

variable {Cat ws leg legs senv}
variable {K : RecordKit} {G : List ℕ} {env : ℕ → NodeParts P} (henv : ∀ j, NPRel Cat ws (senv j) (env j))

theorem sFixedParts_rel (i t : ℕ) (s g : List ℕ) :
    NPRel Cat ws (sFixedParts Cat ws leg i t s g) (nodeParts Cat ws leg K legs G env i (.fixed t s g)) := by
  simp only [sFixedParts, nodeParts]
  rcases Cat.occSelAt ws leg i 0 (Cat.fixed t (legWord ws s) (legWord ws g)) (Cat.flatW (legWord ws s))
    (Cat.flatW (legWord ws g)) with _ | x
  · exact ⟨trivial, trivial, trivial⟩
  · exact sLocalParts_rel _ (spellW_legW s) (spellW_legW g)

theorem sFixedMapParts_rel (i t : ℕ) (s g : List ℕ) :
    NPRel Cat ws (sFixedParts Cat ws leg i t s g) (nodeParts Cat ws leg K legs G env i (.fixedMap t s g)) := by
  simp only [sFixedParts, nodeParts]
  rcases Cat.occSelAt ws leg i 0 (Cat.fixed t (legWord ws s) (legWord ws g)) (Cat.flatW (legWord ws s))
    (Cat.flatW (legWord ws g)) with _ | x
  · exact ⟨trivial, trivial, trivial⟩
  · exact sLocalParts_rel _ (spellW_legW s) (spellW_legW g)

theorem sCupParts_rel (i p : ℕ) :
    NPRel Cat ws (sCupParts Cat ws p) (nodeParts Cat ws leg K legs G env i (.cup p)) := by
  have hX := spellW_nodeW (Cat := Cat) (ws := ws) p
  have hc := localRep_cup (Cat := Cat) (ws := ws) (sNodeW Cat ws p)
  rw [hX] at hc
  exact ⟨hX, ⟨hX, trivial⟩, hc⟩

theorem sIdentParts_rel (i p : ℕ) :
    NPRel Cat ws (sIdentParts Cat ws p) (nodeParts Cat ws leg K legs G env i (.ident p)) := by
  have hX := spellW_nodeW (Cat := Cat) (ws := ws) p
  exact ⟨trivial, ⟨hX, trivial⟩, hX⟩

include henv

theorem sJuxtDisc_rel (a b : ℕ) :
    SOptRel (DRel Cat ws) (sJuxtDisc senv a b) ((env a).disc.bind fun da => (env b).disc.map fun db =>
      .local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil))) := by
  refine optRel_bind_map _ _ (henv a).1 (henv b).1 fun x x' y y' hx hy => ?_
  refine ⟨?_, hx, hy, trivial⟩
  rw [spellW_append, spellW_append, port_rel (spellW_nil Cat ws) hx, port_rel (spellW_nil Cat ws) hy]
  rfl

theorem sJuxtBody_rel (a b : ℕ) :
    SOptRel (BRel Cat ws) (sJuxtBody senv a b) ((env a).body.bind fun ba => (env b).body.map fun bb => ba.append bb) :=
  optRel_bind_map _ _ (henv a).2.1 (henv b).2.1 fun _ _ _ _ hx hy => bodyRel_append hy hx

theorem sJuxtParts_rel (i a b : ℕ) :
    NPRel Cat ws (sJuxtParts senv a b) (nodeParts Cat ws leg K legs G env i (.juxt a b)) :=
  ⟨sJuxtDisc_rel henv a b, sJuxtBody_rel henv a b, trivial⟩

theorem sTensorParts_rel (i a b : ℕ) :
    NPRel Cat ws (sTensorParts senv a b) (nodeParts Cat ws leg K legs G env i (.mtensor a b)) :=
  ⟨sJuxtDisc_rel henv a b, sJuxtBody_rel henv a b,
    optRel_bind_map _ _ (henv a).2.2 (henv b).2.2 fun _ _ _ _ hx hy => ⟨hx, hy⟩⟩

theorem sRotateParts_rel (i a k : ℕ) :
    NPRel Cat ws (sRotateParts Cat ws legs senv a k) (nodeParts Cat ws leg K legs G env i (.rotate a k)) := by
  simp only [sRotateParts, nodeParts]
  rcases optRel_cases (henv a).1 with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
  · rw [h1, h2]; exact ⟨trivial, trivial, trivial⟩
  rw [h1, h2]
  rcases hc : (legs a).bind fun la => splitItems ws k la.2 with _ | c
  · exact ⟨trivial, trivial, trivial⟩
  refine sDiscParts_rel ⟨sWrapItems_rel c.1 hx, rfl, ?_, ?_, ?_⟩
  · rw [spellW_dualW, spellW_ports]
  · rw [spellW_append, spellW_ports, spellW_ports]
  · refine ⟨rfl, ?_, rfl, fun e he => by simp [sRotPiece] at he,
      fun _ => .rotate (Cat.ports ws c.1)⟩
    simp only [sRotPiece]
    rw [spellW_append, spellW_dualW, spellW_ports]

theorem sCloseParts_rel (i a n p : ℕ) :
    NPRel Cat ws (sCloseParts Cat ws legs senv a n p) (nodeParts Cat ws leg K legs G env i (.close a n p)) := by
  simp only [sCloseParts, nodeParts]
  rcases optRel_cases (henv a).1 with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
  · rw [h1, h2]; exact ⟨trivial, trivial, trivial⟩
  rw [h1, h2]
  rcases ((legs a).bind fun la => (splitItems ws n la.2).bind fun c =>
      (splitItems ws (2 * (ws.word p).length) c.2).map fun d => (c, d)) with _ | cd
  · exact ⟨trivial, trivial, trivial⟩
  have hY := spellW_nodeW (Cat := Cat) (ws := ws) p
  have hpp : PieceRep Cat ws (sClosePiece Cat ws p)
      ⟨.pairing, .cap (Cat.flatAddr ws p, true), Cat.flatW (ws.word p) ++ WordNode.dualWord (Cat.flatW (ws.word p)),
        []⟩ := by
    refine ⟨rfl, ?_, rfl, fun _ he => (Option.some.inj he).symm, fun h => by cases h⟩
    simp only [sClosePiece]
    rw [spellW_append, spellW_dualW, hY]
  have hd : DRel Cat ws (.pairing x (Cat.ports ws cd.1.1) (sNodeW Cat ws p) (Cat.ports ws cd.2.2) (sClosePiece Cat ws p))
      (.pairing x' (discLetters Cat ws cd.1.1) (Cat.flatW (ws.word p)) (discLetters Cat ws cd.2.2)
        ⟨.pairing, .cap (Cat.flatAddr ws p, true), Cat.flatW (ws.word p) ++ WordNode.dualWord (Cat.flatW (ws.word p)),
          []⟩) :=
    ⟨hx, spellW_ports _, hY, spellW_ports _, hpp⟩
  exact sDiscParts_rel hd

theorem sApplyParts_rel (i m a : ℕ) :
    NPRel Cat ws (sCompParts (senv a) (senv m)) (nodeParts Cat ws leg K legs G env i (.apply m a)) :=
  sCompParts_rel (henv a) (henv m)

theorem sScalarParts_rel (i c a : ℕ) :
    NPRel Cat ws (senv a) (nodeParts Cat ws leg K legs G env i (.scalar c a)) :=
  henv a

theorem sBendParts_rel (i a n : ℕ) :
    NPRel Cat ws (sBendParts Cat ws legs senv a n) (nodeParts Cat ws leg K legs G env i (.bend a n)) := by
  simp only [sBendParts, nodeParts]
  rcases optRel_cases (henv a).1 with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
  · rw [h1, h2]; exact ⟨trivial, trivial, trivial⟩
  rw [h1, h2]
  rcases hc : (legs a).bind fun la => splitItems ws n la.1 with _ | c
  · exact ⟨trivial, trivial, trivial⟩
  have hcup := localRep_cup (Cat := Cat) (ws := ws) (Cat.ports ws (dualItems c.1))
  rw [spellW_ports] at hcup
  exact sDiscParts_rel ⟨spellW_ports _, ⟨hcup, spellW_ports _⟩, spellW_ports _, hx, trivial⟩

end Kinds

end SymPlGH.Paper.Section14Record
