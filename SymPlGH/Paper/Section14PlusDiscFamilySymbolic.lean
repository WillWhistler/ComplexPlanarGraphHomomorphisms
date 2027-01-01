module

public import SymPlGH.Paper.Section14PlusDiscFamilyProgram
public import SymPlGH.Paper.Section14PlusCapPruned

/-!
# The discs of `D⁺` written with the nodes of the program (Lemma 14.36)

A string of a disc of `D⁺` is written as a list of ports, nodes of the program of the expansion with an orientation
(Section 14.10: "its strings are nodes of the program"), and it is spelled letter by letter by `portWordAt`. A disc
written so (a *symbolic disc*, `SDisc`) has the same constructions as the disc it spells; its parts keep their kind,
their two strings as ports and, where it is kept, their compressed expression.

* `DiscRel`, `BodyRel`, `TermRel`: **a disc written with strings of another kind**: the same constructions, the strings
  related by a spelling map, the parts of the local tensors in the ports by `RL`, the other parts by `RA`;
* `discPrunedFamily_rel`: related discs have related pruned families, at the same positions;
* `SItem`, `spellW`, `SPiece`, `PieceRep`, `LocalRep`: the symbolic strings and parts;
* `sEntry`: the entry of a symbolic disc;
* `discPrunedFamily_entries`: **the entries of the pruned family of a disc are the entries of the pruned family of a
  symbolic disc that spells it**;
* `SNodeParts`, `NPRel`: the parts of a node written with the nodes of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

/-! ## Discs written with strings of another kind -/

section Rel

variable {W W' A A' : Type} (sp : List W → List W') (RA RL : A → A' → Prop)

/-- **A composite written with strings of another kind**: the same shape, the strings spelled by `sp`, the parts
related by `R`. -/
def TermRel (R : A → A' → Prop) : Term W A → Term W' A' → Prop
  | .atom a, .atom a' => R a a'
  | .ident w, .ident w' => sp w = w'
  | .comp f g, .comp f' g' => TermRel R f f' ∧ TermRel R g g'
  | .tensor f g, .tensor f' g' => TermRel R f f' ∧ TermRel R g g'
  | _, _ => False

mutual
/-- **A disc written with strings of another kind**: the same constructions, the strings spelled by `sp`, the parts
of the local tensor in its port related by `RL`, the other parts by `RA`. -/
def DiscRel : Disc W A → Disc W' A' → Prop
  | .local p none b, .local p' none b' => sp p = p' ∧ BodyRel b b'
  | .local p (some l) b, .local p' (some l') b' => sp p = p' ∧ TermRel sp RL l l' ∧ BodyRel b b'
  | .wrap p X chi d, .wrap p' X' chi' d' => sp p = p' ∧ sp X = X' ∧ TermRel sp RA chi chi' ∧ DiscRel d d'
  | .bend X, .bend X' => sp X = X'
  | .pairing d L Y R a, .pairing d' L' Y' R' a' => DiscRel d d' ∧ sp L = L' ∧ sp Y = Y' ∧ sp R = R' ∧ RA a a'
  | .bendFront p d X, .bendFront p' d' X' => sp p = p' ∧ DiscRel d d' ∧ sp X = X'
  | _, _ => False

/-- The discs and legs of a construction (C1) written with strings of another kind. -/
def BodyRel : Body W A → Body W' A' → Prop
  | .nil, .nil => True
  | .disc d r, .disc d' r' => DiscRel d d' ∧ BodyRel r r'
  | .leg w r, .leg w' r' => sp w = w' ∧ BodyRel r r'
  | _, _ => False
end

variable {sp RA RL}

theorem discTag_rel : ∀ {d : Disc W A} {d' : Disc W' A'}, DiscRel sp RA RL d d' → discTag d = discTag d'
  | .local _ none _, .local _ none _, _ => rfl
  | .local _ (some _) _, .local _ (some _) _, _ => rfl
  | .wrap _ _ _ _, .wrap _ _ _ _, _ => rfl
  | .bend _, .bend _, _ => rfl
  | .pairing _ _ _ _ _, .pairing _ _ _ _ _, _ => rfl
  | .bendFront _ _ _, .bendFront _ _ _, _ => rfl
  | .local _ none _, .local _ (some _) _, h => h.elim
  | .local _ (some _) _, .local _ none _, h => h.elim

/-- **Related discs have spelled ports.** -/
theorem port_rel (hsp : sp [] = []) : ∀ {d : Disc W A} {d' : Disc W' A'}, DiscRel sp RA RL d d' →
    sp d.port = d'.port
  | .local _ none _, .local _ none _, h => h.1
  | .local _ (some _) _, .local _ (some _) _, h => h.1
  | .wrap _ _ _ _, .wrap _ _ _ _, h => h.1
  | .bend _, .bend _, _ => hsp
  | .pairing _ _ _ _ _, .pairing _ _ _ _ _, h => by rw [Disc.port, Disc.port]; exact port_rel hsp h.1
  | .bendFront _ _ _, .bendFront _ _ _, h => h.1
  | .local _ none _, .local _ (some _) _, h => h.elim
  | .local _ (some _) _, .local _ none _, h => h.elim

/-! ## Related pruned families -/

/-- Entries of two families related: the discs related, the positions equal. -/
def EntryRel (sp : List W → List W') (RA RL : A → A' → Prop) (e : Disc W A × List Step)
    (e' : Disc W' A' × List Step) : Prop :=
  DiscRel sp RA RL e.1 e'.1 ∧ e.2 = e'.2

theorem entryRel_map (f : List Step → List Step) : ∀ {l : List (Disc W A × List Step)}
    {l' : List (Disc W' A' × List Step)}, List.Forall₂ (EntryRel sp RA RL) l l' →
    List.Forall₂ (EntryRel sp RA RL) (l.map fun e => (e.1, f e.2)) (l'.map fun e => (e.1, f e.2))
  | [], [], _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h t => List.Forall₂.cons ⟨h.1, congrArg f h.2⟩ (entryRel_map f t)

theorem sdisc_forall₂_append' {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₁' : List β} {l₂ : List α}
    {l₂' : List β}, List.Forall₂ R l₁ l₁' → List.Forall₂ R l₂ l₂' → List.Forall₂ R (l₁ ++ l₂) (l₁' ++ l₂')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, List.Forall₂.cons h t, h2 => List.Forall₂.cons h (sdisc_forall₂_append' t h2)

theorem sdisc_forall₂_tail' {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    List.Forall₂ R l.tail l'.tail
  | [], [], _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons _ t => t

variable (leaf : Disc W A → Bool) (leaf' : Disc W' A' → Bool)
  (hleaf : ∀ d d', DiscRel sp RA RL d d' → leaf d = leaf' d')
include hleaf

mutual
/-- **Related discs have related pruned families**, at the same positions. -/
theorem discPrunedFamily_rel : ∀ (d : Disc W A) (d' : Disc W' A'), DiscRel sp RA RL d d' →
    List.Forall₂ (EntryRel sp RA RL) (discPrunedFamily leaf d) (discPrunedFamily leaf' d')
  | .local p none b, .local p' none b', h => by
      rw [discPrunedFamily, discPrunedFamily]
      exact List.Forall₂.cons ⟨h, rfl⟩ (bodyPrunedFamily_rel b b' h.2)
  | .local p (some l) b, .local p' (some l') b', h => by
      rw [discPrunedFamily, discPrunedFamily]
      exact List.Forall₂.cons ⟨h, rfl⟩ (entryRel_map (Step.compR :: ·) (bodyPrunedFamily_rel b b' h.2.2))
  | .wrap p X chi d, .wrap p' X' chi' d', h => by
      rw [discPrunedFamily, discPrunedFamily]
      exact List.Forall₂.cons ⟨h, rfl⟩
        (entryRel_map ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ ·) (discPrunedFamily_rel d d' h.2.2.2))
  | .bend X, .bend X', h => by
      rw [discPrunedFamily, discPrunedFamily]
      exact List.Forall₂.cons ⟨h, rfl⟩ List.Forall₂.nil
  | .pairing d L Y R a, .pairing d' L' Y' R' a', h => by
      rw [discPrunedFamily, discPrunedFamily]
      refine List.Forall₂.cons ⟨h, rfl⟩ ?_
      have hl := hleaf _ _ h
      have hd := discPrunedFamily_rel d d' h.1
      rw [← hl]
      split_ifs
      · exact entryRel_map (Step.compL :: ·) (sdisc_forall₂_tail' hd)
      · exact entryRel_map (Step.compL :: ·) hd
  | .bendFront p d X, .bendFront p' d' X', h => by
      rw [discPrunedFamily, discPrunedFamily]
      exact List.Forall₂.cons ⟨h, rfl⟩ (entryRel_map (Step.compR :: Step.tens_l :: ·) (discPrunedFamily_rel d d' h.2.1))
  | .local _ none _, .local _ (some _) _, h => h.elim
  | .local _ (some _) _, .local _ none _, h => h.elim
  | .local _ none _, .wrap _ _ _ _, h => h.elim
  | .local _ none _, .bend _, h => h.elim
  | .local _ none _, .pairing _ _ _ _ _, h => h.elim
  | .local _ none _, .bendFront _ _ _, h => h.elim
  | .local _ (some _) _, .wrap _ _ _ _, h => h.elim
  | .local _ (some _) _, .bend _, h => h.elim
  | .local _ (some _) _, .pairing _ _ _ _ _, h => h.elim
  | .local _ (some _) _, .bendFront _ _ _, h => h.elim
  | .wrap _ _ _ _, .local _ _ _, h => by cases h
  | .wrap _ _ _ _, .bend _, h => h.elim
  | .wrap _ _ _ _, .pairing _ _ _ _ _, h => h.elim
  | .wrap _ _ _ _, .bendFront _ _ _, h => h.elim
  | .bend _, .local _ _ _, h => by cases h
  | .bend _, .wrap _ _ _ _, h => h.elim
  | .bend _, .pairing _ _ _ _ _, h => h.elim
  | .bend _, .bendFront _ _ _, h => h.elim
  | .pairing _ _ _ _ _, .local _ _ _, h => by cases h
  | .pairing _ _ _ _ _, .wrap _ _ _ _, h => h.elim
  | .pairing _ _ _ _ _, .bend _, h => h.elim
  | .pairing _ _ _ _ _, .bendFront _ _ _, h => h.elim
  | .bendFront _ _ _, .local _ _ _, h => by cases h
  | .bendFront _ _ _, .wrap _ _ _ _, h => h.elim
  | .bendFront _ _ _, .bend _, h => h.elim
  | .bendFront _ _ _, .pairing _ _ _ _ _, h => h.elim

theorem bodyPrunedFamily_rel : ∀ (b : Body W A) (b' : Body W' A'), BodyRel sp RA RL b b' →
    List.Forall₂ (EntryRel sp RA RL) (bodyPrunedFamily leaf b) (bodyPrunedFamily leaf' b')
  | .nil, .nil, _ => by rw [bodyPrunedFamily, bodyPrunedFamily]; exact List.Forall₂.nil
  | .disc d r, .disc d' r', h => by
      rw [bodyPrunedFamily, bodyPrunedFamily]
      exact sdisc_forall₂_append' (entryRel_map (Step.tens_l :: ·) (discPrunedFamily_rel d d' h.1))
        (entryRel_map (Step.tens_r :: ·) (bodyPrunedFamily_rel r r' h.2))
  | .leg w r, .leg w' r', h => by
      rw [bodyPrunedFamily, bodyPrunedFamily]
      exact entryRel_map (Step.tens_r :: ·) (bodyPrunedFamily_rel r r' h.2)
  | .nil, .disc _ _, h => h.elim
  | .nil, .leg _ _, h => h.elim
  | .disc _ _, .nil, h => h.elim
  | .disc _ _, .leg _ _, h => h.elim
  | .leg _ _, .nil, h => h.elim
  | .leg _ _, .disc _ _, h => h.elim
end

omit hleaf

end Rel

/-! ## Distinct positions -/

section Positions

variable {W A : Type}

theorem snd_map_pos (f : List Step → List Step) (l : List (Disc W A × List Step)) :
    (l.map fun e => (e.1, f e.2)).map Prod.snd = (l.map Prod.snd).map f := by
  simp [List.map_map, Function.comp_def]

theorem nodup_map_cons (s : Step) {l : List (List Step)} (h : l.Nodup) : (l.map (s :: ·)).Nodup :=
  h.map (fun _ _ hab => List.cons_injective hab)

theorem nodup_map_append (q : List Step) {l : List (List Step)} (h : l.Nodup) : (l.map (q ++ ·)).Nodup :=
  h.map (fun _ _ hab => List.append_cancel_left hab)

variable (leaf : Disc W A → Bool)

mutual
/-- **The positions of the pruned family of a disc are distinct.** -/
theorem nodup_discPrunedFamily : ∀ d : Disc W A, ((discPrunedFamily leaf d).map Prod.snd).Nodup
  | .local p none b => by
      rw [discPrunedFamily, List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, nodup_bodyPrunedFamily b⟩
      exact nil_not_mem_bodyPruned b h
  | .local p (some l) b => by
      rw [discPrunedFamily, List.map_cons, List.nodup_cons, snd_map_pos (Step.compR :: ·)]
      exact ⟨by simp, nodup_map_cons _ (nodup_bodyPrunedFamily b)⟩
  | .wrap p X chi d => by
      rw [discPrunedFamily, List.map_cons, List.nodup_cons,
        snd_map_pos ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ ·)]
      exact ⟨by simp, nodup_map_append _ (nodup_discPrunedFamily d)⟩
  | .bend x => by simp [discPrunedFamily]
  | .pairing d L Y R pp => by
      rw [discPrunedFamily, List.map_cons, List.nodup_cons, snd_map_pos (Step.compL :: ·)]
      refine ⟨by simp, nodup_map_cons _ ?_⟩
      split_ifs
      · exact (nodup_discPrunedFamily d).sublist ((List.tail_sublist _).map _)
      · exact nodup_discPrunedFamily d
  | .bendFront q d x => by
      rw [discPrunedFamily, List.map_cons, List.nodup_cons, snd_map_pos (Step.compR :: Step.tens_l :: ·)]
      exact ⟨by simp, (nodup_map_cons _ (nodup_map_cons _ (nodup_discPrunedFamily d))).map_on
        (fun _ _ _ _ h => h) |> fun h => by simpa [List.map_map, Function.comp_def] using h⟩

theorem nodup_bodyPrunedFamily : ∀ b : Body W A, ((bodyPrunedFamily leaf b).map Prod.snd).Nodup
  | .nil => by simp [bodyPrunedFamily]
  | .disc d r => by
      rw [bodyPrunedFamily, List.map_append, snd_map_pos (Step.tens_l :: ·), snd_map_pos (Step.tens_r :: ·),
        List.nodup_append]
      refine ⟨nodup_map_cons _ (nodup_discPrunedFamily d), nodup_map_cons _ (nodup_bodyPrunedFamily r), ?_⟩
      intro a ha b hb hab
      simp only [List.mem_map] at ha hb
      obtain ⟨a', -, rfl⟩ := ha
      obtain ⟨b', -, rfl⟩ := hb
      simp at hab
  | .leg w r => by
      rw [bodyPrunedFamily, snd_map_pos (Step.tens_r :: ·)]
      exact nodup_map_cons _ (nodup_bodyPrunedFamily r)

theorem nil_not_mem_bodyPruned : ∀ b : Body W A, [] ∉ (bodyPrunedFamily leaf b).map Prod.snd
  | .nil => by simp [bodyPrunedFamily]
  | .disc d r => by
      rw [bodyPrunedFamily, List.map_append, snd_map_pos (Step.tens_l :: ·), snd_map_pos (Step.tens_r :: ·)]
      simp
  | .leg w r => by
      rw [bodyPrunedFamily, snd_map_pos (Step.tens_r :: ·)]
      simp
end

/-- In a list with distinct positions, the search for the position of a member finds the member. -/
theorem find_pos_of_nodup {D : Type} : ∀ {l : List (D × List Step)}, (l.map Prod.snd).Nodup →
    ∀ {e : D × List Step}, e ∈ l → l.find? (fun x => decide (x.2 = e.2)) = some e
  | [], _, _, he => by simp at he
  | a :: t, h, e, he => by
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.find?_cons]
      rcases List.mem_cons.mp he with rfl | he'
      · simp
      · have hne : a.2 ≠ e.2 := fun hq => h.1 (hq ▸ List.mem_map_of_mem he')
        simp only [hne, decide_false]
        exact find_pos_of_nodup h.2 he'

end Positions

/-! ## Symbolic strings and parts -/

section Symbolic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A letter of a symbolic string**: a port, a node of the program of the expansion with an orientation. -/
abbrev SItem : Type := ℕ × Bool

/-- The string of a letter of a symbolic string. -/
def spellItem (q : SItem) : Word := portWordAt (Cat.plusProgram ws) q

/-- **The string spelled by a symbolic string.** -/
def spellW (w : List SItem) : Word := w.flatMap (spellItem Cat ws)

theorem spellW_nil : spellW Cat ws [] = [] := rfl

/-- **A part written symbolically**: its kind, its compressed expression where it is kept, its two strings. -/
structure SPiece (P : PlusData) where
  kind : PieceKind
  expr : Option (CExpr P.R.signature)
  src : List SItem
  tgt : List SItem

/-- Expressions omitted by the symbolic disc are cups and rotation caps on
the leaf ports of a spelled string. A closing retains its single cap. -/
inductive OmittedPiece : Piece P → Prop
  | bend (v : List SItem) : OmittedPiece ((plusKinds Cat ws).cup (spellW Cat ws v))
  | rotate (v : List SItem) :
      OmittedPiece ⟨.pairing, Cat.capPorts ws (leafPorts Cat ws (spellW Cat ws v)),
        WordNode.dualWord (spellW Cat ws v) ++ spellW Cat ws v, []⟩

/-- **A symbolic part spells a part**: the same kind, the strings spelled, the expression, where it is kept, the
expression of the part. -/
def PieceRep (sp : SPiece P) (p : Piece P) : Prop :=
  sp.kind = p.kind ∧ spellW Cat ws sp.src = p.src ∧ spellW Cat ws sp.tgt = p.tgt ∧
    (∀ e, sp.expr = some e → e = p.expr) ∧ (sp.expr = none → OmittedPiece Cat ws p)

/-- **A symbolic part of a local tensor in a port spells a part**: a local tensor with its expression kept, or a cup. -/
def LocalRep (sp : SPiece P) (p : Piece P) : Prop :=
  PieceRep Cat ws sp p ∧ (sp.kind = .local → sp.expr = some p.expr) ∧
    (sp.kind ≠ .local → ∃ X, p = (plusKinds Cat ws).cup X)

/-- Symbolic discs, constructions and composites. -/
abbrev SDisc (P : PlusData) : Type := Disc SItem (SPiece P)
abbrev SBody (P : PlusData) : Type := Body SItem (SPiece P)
abbrev STerm (P : PlusData) : Type := Term SItem (SPiece P)

/-- **A symbolic disc spells a disc.** -/
abbrev DRel : SDisc P → Disc Letter (Piece P) → Prop := DiscRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws)

/-- The expressions of the local tensors of a symbolic composite. -/
def sTermLocals : STerm P → List (CExpr P.R.signature)
  | .atom a => if a.kind = .local then a.expr.toList else []
  | .ident _ => []
  | .comp f g => sTermLocals f ++ sTermLocals g
  | .tensor f g => sTermLocals f ++ sTermLocals g

/-- The expressions of the local tensors of the local tensor in the port of a symbolic disc. -/
def sDiscLocals : SDisc P → List (CExpr P.R.signature)
  | .local _ (some l) _ => sTermLocals l
  | _ => []

variable {Cat ws}

theorem sTermLocals_rel : ∀ {l : STerm P} {l' : Term Letter (Piece P)}, TermRel (spellW Cat ws) (LocalRep Cat ws) l l' →
    sTermLocals l = termLocals l'
  | .atom a, .atom a', h => by
      simp only [sTermLocals, termLocals, ← h.1.1]
      split_ifs with hk
      · rw [h.2.1 hk, Option.toList_some]
      · rfl
  | .ident _, .ident _, _ => rfl
  | .comp f g, .comp f' g', h => by
      simp only [sTermLocals, termLocals, sTermLocals_rel h.1, sTermLocals_rel h.2]
  | .tensor f g, .tensor f' g', h => by
      simp only [sTermLocals, termLocals, sTermLocals_rel h.1, sTermLocals_rel h.2]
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

theorem sDiscLocals_rel : ∀ {d : SDisc P} {d' : Disc Letter (Piece P)}, DRel Cat ws d d' →
    sDiscLocals d = discLocals d'
  | .local _ none _, .local _ none _, _ => rfl
  | .local _ (some _) _, .local _ (some _) _, h => sTermLocals_rel h.2.1
  | .wrap _ _ _ _, .wrap _ _ _ _, _ => rfl
  | .bend _, .bend _, _ => rfl
  | .pairing _ _ _ _ _, .pairing _ _ _ _ _, _ => rfl
  | .bendFront _ _ _, .bendFront _ _ _, _ => rfl
  | .local _ none _, .local _ (some _) _, h => h.elim
  | .local _ (some _) _, .local _ none _, h => h.elim

variable (Cat ws)

/-- **The entry of a symbolic disc at its position**: its construction, its spelled port, its position, the
expressions of the local tensors of its local tensor in its port, and the key at its position in `keys`. -/
def sEntry (keys : List (List Step × WrapKey)) (e : SDisc P × List Step) : DiscEntry P :=
  (discTag e.1, spellW Cat ws e.1.port, e.2, sDiscLocals e.1, discKeyAt keys e.2)

variable {Cat ws}

theorem map_entries_of_forall₂ (keys : List (List Step × WrapKey)) :
    ∀ {l : List (SDisc P × List Step)} {l' : List (Disc Letter (Piece P) × List Step)},
    List.Forall₂ (EntryRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws)) l l' →
    l'.map (discEntryOf keys) = l.map (sEntry Cat ws keys)
  | [], [], _ => rfl
  | e :: l, e' :: l', List.Forall₂.cons h t => by
      rw [List.map_cons, List.map_cons, map_entries_of_forall₂ keys t]
      congr 1
      simp only [discEntryOf, sEntry]
      rw [← h.2, discTag_rel h.1, port_rel (spellW_nil Cat ws) h.1, sDiscLocals_rel h.1]

/-- **The entries of the pruned family of a disc are the entries of the pruned family of a symbolic disc that spells
it**, where the pruning marks agree on the discs that spell each other. -/
theorem discPrunedFamily_entries (keys : List (List Step × WrapKey)) (leaf : Disc Letter (Piece P) → Bool)
    (sleaf : SDisc P → Bool) (hleaf : ∀ d d', DRel Cat ws d d' → sleaf d = leaf d') {Δs : SDisc P}
    {Δ : Disc Letter (Piece P)} (h : DRel Cat ws Δs Δ) :
    (discPrunedFamily leaf Δ).map (discEntryOf keys) = (discPrunedFamily sleaf Δs).map (sEntry Cat ws keys) :=
  map_entries_of_forall₂ keys (discPrunedFamily_rel sleaf leaf hleaf Δs Δ h)

/-- The same, for the reversed families. -/
theorem discPrunedFamily_entries_reverse (keys : List (List Step × WrapKey)) (leaf : Disc Letter (Piece P) → Bool)
    (sleaf : SDisc P → Bool) (hleaf : ∀ d d', DRel Cat ws d d' → sleaf d = leaf d') {Δs : SDisc P}
    {Δ : Disc Letter (Piece P)} (h : DRel Cat ws Δs Δ) :
    (discPrunedFamily leaf Δ).reverse.map (discEntryOf keys) =
      (discPrunedFamily sleaf Δs).reverse.map (sEntry Cat ws keys) := by
  rw [List.map_reverse, List.map_reverse, discPrunedFamily_entries keys leaf sleaf hleaf h]

/-! ## The readout marks -/

variable (Cat ws) (Q : Letter → Prop) [DecidablePred Q]

/-- **The readout mark of a symbolic disc**: a pairing whose paired string, spelled, has a letter outside `Q`. -/
def sReadCapLeaf : SDisc P → Bool
  | .pairing _ _ Y _ _ => !(spellW Cat ws Y).all (fun a => decide (Q a))
  | _ => false

variable {Cat ws}

theorem sReadCapLeaf_rel : ∀ (d : SDisc P) (d' : Disc Letter (Piece P)), DRel Cat ws d d' →
    sReadCapLeaf Cat ws Q d = readCapLeaf Q d'
  | .pairing _ _ _ _ _, .pairing _ _ _ _ _, h => by simp only [sReadCapLeaf, readCapLeaf, h.2.2.1]
  | .local _ none _, .local _ none _, _ => rfl
  | .local _ (some _) _, .local _ (some _) _, _ => rfl
  | .wrap _ _ _ _, .wrap _ _ _ _, _ => rfl
  | .bend _, .bend _, _ => rfl
  | .bendFront _ _ _, .bendFront _ _ _, _ => rfl
  | .local _ none _, .local _ (some _) _, h => h.elim
  | .local _ (some _) _, .local _ none _, h => h.elim
  | .local _ _ _, .wrap _ _ _ _, h => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bend _, h => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .pairing _ _ _ _ _, h => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bendFront _ _ _, h => by cases ‹Option _› <;> exact h.elim
  | .wrap _ _ _ _, .local _ _ _, h => by cases h
  | .wrap _ _ _ _, .bend _, h => h.elim
  | .wrap _ _ _ _, .pairing _ _ _ _ _, h => h.elim
  | .wrap _ _ _ _, .bendFront _ _ _, h => h.elim
  | .bend _, .local _ _ _, h => by cases h
  | .bend _, .wrap _ _ _ _, h => h.elim
  | .bend _, .pairing _ _ _ _ _, h => h.elim
  | .bend _, .bendFront _ _ _, h => h.elim
  | .pairing _ _ _ _ _, .local _ _ _, h => by cases h
  | .pairing _ _ _ _ _, .wrap _ _ _ _, h => h.elim
  | .pairing _ _ _ _ _, .bend _, h => h.elim
  | .pairing _ _ _ _ _, .bendFront _ _ _, h => h.elim
  | .bendFront _ _ _, .local _ _ _, h => by cases h
  | .bendFront _ _ _, .wrap _ _ _ _, h => h.elim
  | .bendFront _ _ _, .bend _, h => h.elim
  | .bendFront _ _ _, .pairing _ _ _ _ _, h => h.elim

/-! ## The parts of a node, symbolically -/

/-- Two optional values related, or both absent. -/
def SOptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

/-- **The parts of a node written with the nodes of the program.** -/
structure SNodeParts (P : PlusData) where
  disc : Option (SDisc P)
  body : Option (SBody P)
  port : Option (STerm P)

variable (Cat ws)

/-- **Symbolic parts spell the parts of a node**: the disc, the construction and the local tensor in the port, whose
parts keep their expressions. -/
def NPRel (s : SNodeParts P) (n : NodeParts P) : Prop :=
  SOptRel (DRel Cat ws) s.disc n.disc ∧
    SOptRel (BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws)) s.body n.body ∧
    SOptRel (TermRel (spellW Cat ws) (LocalRep Cat ws)) s.port n.port

end Symbolic

end SymPlGH.Paper.Section14Record
