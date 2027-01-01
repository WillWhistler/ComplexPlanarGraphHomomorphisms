module

public import SymPlGH.Paper.Section14DiscLinkedRot

/-!
# The shapes of the parts of the discs: cups in a front, rotations and closings (Section 14.10, Lemma 14.55)

A composite of parts has its **facts** (`TermFacts`) when it is built from blocks with their starts and its parts have
their shapes. The facts of a composite pass to its factors when the second factor of a composite does not start with a
coupon (`termFacts_comp_inv`, `termFacts_tensor_inv`), and the parts of a disc and of a construction (C1) never do.

The cup of a string of listed letters placed in the front of a disc, pushed into its family, keeps the facts of its term
(`termFacts_insertCup`, `termFacts_insertCups`): every new part is the cup of the string, and every new identity is on a
part of the front of a construction (C1), of a pairing or of a bend. The wraps by the duals of the factors of a list of
items and the pairings of a rotation and of a closing keep them as well.

The parts of a node that places a cup in a front, of a rotation and of a closing have their blocks and their shapes when
those of the earlier nodes have them (`nodeFacts_placeCup`, `nodeFacts_rotate`, `nodeFacts_close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## The facts of a composite -/

/-- **The facts of a composite of parts**: it is built from blocks with their starts, and its parts have their
shapes. -/
def TermFacts (t : Term Letter (Piece P)) : Prop := TermBlocks Cat ws t ∧ AtomShapes Cat ws t

theorem startBlocks_comp_inv {f g : CExpr P.R.signature} (h : StartBlocks Cat ws (.comp f g))
    (hg : ∀ k r, g ≠ .comp (.occ k) r) : StartBlocks Cat ws f ∧ StartBlocks Cat ws g := by
  generalize hc : CExpr.comp f g = c at h
  cases h with
  | comp h1 h2 => injection hc with e1 e2; subst e1 e2; exact ⟨h1, h2⟩
  | block lg k u v _ =>
      unfold PlusCatalogue.wrapOcc at hc
      injection hc with _ e2
      exact absurd e2 (hg k _)
  | cross s c p _ => unfold PlusCatalogue.crossProgram at hc; cases hc
  | identity _ => cases hc
  | cup _ => cases hc
  | cap _ => cases hc
  | tensor _ _ => cases hc

theorem startBlocks_tensor_inv {f g : CExpr P.R.signature} (h : StartBlocks Cat ws (.tensor f g)) :
    StartBlocks Cat ws f ∧ StartBlocks Cat ws g := by
  generalize hc : CExpr.tensor f g = c at h
  cases h with
  | tensor h1 h2 => injection hc with e1 e2; subst e1 e2; exact ⟨h1, h2⟩
  | block lg k u v _ => unfold PlusCatalogue.wrapOcc at hc; cases hc
  | cross s c p _ => unfold PlusCatalogue.crossProgram at hc; cases hc
  | identity _ => cases hc
  | cup _ => cases hc
  | cap _ => cases hc
  | comp _ _ => cases hc

variable {Cat ws}

theorem termFacts_comp {f g : Term Letter (Piece P)} (hf : TermFacts Cat ws f) (hg : TermFacts Cat ws g) :
    TermFacts Cat ws (.comp f g) :=
  ⟨termBlocks_comp Cat ws hf.1 hg.1, atomShapes_comp Cat ws hf.2 hg.2⟩

theorem termFacts_tensor {f g : Term Letter (Piece P)} (hf : TermFacts Cat ws f) (hg : TermFacts Cat ws g) :
    TermFacts Cat ws (.tensor f g) :=
  ⟨termBlocks_tensor Cat ws hf.1 hg.1, atomShapes_tensor Cat ws hf.2 hg.2⟩

theorem termFacts_ident {w : Word} (h : Cat.Listed w) : TermFacts Cat ws (.ident w) :=
  ⟨termBlocks_ident Cat ws w, atomShapes_ident Cat ws h⟩

theorem termFacts_atom {a : Piece P} (hb : StartBlocks Cat ws a.expr) (h : PieceShape Cat ws a) :
    TermFacts Cat ws (.atom a) :=
  ⟨termBlocks_atom Cat ws hb, atomShapes_atom Cat ws h⟩

theorem termFacts_comp_inv {f g : Term Letter (Piece P)} (h : TermFacts Cat ws (.comp f g))
    (hg : ∀ k r, flatten Cat ws g ≠ .comp (.occ k) r) : TermFacts Cat ws f ∧ TermFacts Cat ws g := by
  obtain ⟨b1, b2⟩ := startBlocks_comp_inv Cat ws h.1 hg
  obtain ⟨s1, s2⟩ := (atomShapes_comp_iff Cat ws).mp h.2
  exact ⟨⟨b1, s1⟩, b2, s2⟩

theorem termFacts_tensor_inv {f g : Term Letter (Piece P)} (h : TermFacts Cat ws (.tensor f g)) :
    TermFacts Cat ws f ∧ TermFacts Cat ws g := by
  obtain ⟨b1, b2⟩ := startBlocks_tensor_inv Cat ws h.1
  obtain ⟨s1, s2⟩ := (atomShapes_tensor_iff Cat ws).mp h.2
  exact ⟨⟨b1, s1⟩, b2, s2⟩

theorem TermFacts.ident_listed {w : Word} (h : TermFacts Cat ws (.ident w)) : Cat.Listed w :=
  h.2.2 w (by simp [Term.idents])

theorem TermFacts.atom_shape {a : Piece P} (h : TermFacts Cat ws (.atom a)) : PieceShape Cat ws a :=
  ((atomShapes_iff Cat ws _).mp h.2).1 a (by simp [Term.parts])

/-- The written-out juxtaposition of a construction (C1) is an identity or a juxtaposition. -/
theorem flatten_body_ne (b : Body Letter (Piece P)) (k : Fin P.R.signature.coupons) (r : CExpr P.R.signature) :
    flatten Cat ws (Body.term (plusKinds Cat ws) b) ≠ .comp (.occ k) r := by
  cases b <;> simp [Body.term, flatten, PlusCatalogue.idPorts, leafPorts]

theorem flatten_tensor_ne (f g : Term Letter (Piece P)) (k : Fin P.R.signature.coupons) (r : CExpr P.R.signature) :
    flatten Cat ws (.tensor f g) ≠ .comp (.occ k) r := by
  simp [flatten]

theorem flatten_comp_tensor_ne (f g h : Term Letter (Piece P)) (k : Fin P.R.signature.coupons)
    (r : CExpr P.R.signature) : flatten Cat ws (.comp (.tensor f g) h) ≠ .comp (.occ k) r := by
  simp [flatten]

/-! ## The new parts: cups and pairings -/

private theorem idPorts_blocksOf : ∀ ps : List (ℕ × Bool), BlocksOf (fun _ => False) (Cat.idPorts ws ps)
  | [] => .identity _
  | [_] => .identity _
  | _ :: _ :: ps => .tensor (.identity _) (idPorts_blocksOf (_ :: ps))

private theorem capPorts_blocksOf : ∀ ps : List (ℕ × Bool), BlocksOf (fun _ => False) (Cat.capPorts ws ps)
  | [] => .identity _
  | [_] => .cap _
  | _ :: _ :: ps => .comp (.tensor (idPorts_blocksOf _) (.tensor (.cap _) (idPorts_blocksOf _)))
      (capPorts_blocksOf (_ :: ps))

theorem listed_dualStr {X : Word} (hX : Cat.Listed X) : Cat.Listed (dualStr (plusKinds Cat ws) X) := by
  rw [dualStr_eq]; simpa using hX

/-- **The cup of a string of listed letters** has its facts. -/
theorem termFacts_cup {X : Word} (hX : Cat.Listed X) : TermFacts Cat ws (.atom ((plusKinds Cat ws).cup X)) :=
  termFacts_atom (startBlocks_cupPorts Cat ws _)
    ⟨fun h => by simp [plusKinds] at h, fun _ => blocksOf_cupPorts Cat ws _, by simp [plusKinds],
      by simp [plusKinds, hX]⟩

/-- A cup with the shape of a part is on listed letters. -/
theorem listed_of_cup {Y : Word} (h : TermFacts Cat ws (.atom ((plusKinds Cat ws).cup Y))) : Cat.Listed Y := by
  have := h.atom_shape.2.2.2
  simp only [plusKinds, PlusCatalogue.listed_append] at this
  exact this.1

theorem listed_take {w : Word} (h : Cat.Listed w) (n : ℕ) : Cat.Listed (w.take n) :=
  fun a ha => h a (List.mem_of_mem_take ha)

theorem listed_drop {w : Word} (h : Cat.Listed w) (n : ℕ) : Cat.Listed (w.drop n) :=
  fun a ha => h a (List.mem_of_mem_drop ha)

theorem listed_insert {w X : Word} (h : Cat.Listed w) (hX : Cat.Listed X) (n : ℕ) :
    Cat.Listed (w.take n ++ (X ++ dualStr (plusKinds Cat ws) X) ++ w.drop n) := by
  simp only [PlusCatalogue.listed_append]
  exact ⟨⟨listed_take h n, hX, listed_dualStr hX⟩, listed_drop h n⟩

/-- The pairing of a rotation, the caps of the letters of `Y^∨ Y`, has its facts. -/
theorem termFacts_rotPairing {Y : Word} (hY : Cat.Listed Y) :
    TermFacts Cat ws (.atom (⟨.pairing, Cat.capPorts ws (leafPorts Cat ws Y), WordNode.dualWord Y ++ Y, []⟩ : Piece P)) :=
  termFacts_atom (startBlocks_capPorts Cat ws _) (by
    refine ⟨fun h => (nomatch h), fun _ => capPorts_blocksOf _, ?_, by simp⟩
    simp only [PlusCatalogue.listed_append, PlusCatalogue.listed_dual]; exact ⟨hY, hY⟩)

/-- The pairing of a closing, the cap of a node of the program, has its facts. -/
theorem termFacts_closePairing {Y : Word} (q : ℕ × Bool) (hY : Cat.Listed Y) :
    TermFacts Cat ws (.atom (⟨.pairing, .cap q, Y ++ WordNode.dualWord Y, []⟩ : Piece P)) :=
  termFacts_atom (StartBlocks.cap _) (by
    refine ⟨fun h => (nomatch h), fun _ => BlocksOf.cap _, ?_, by simp⟩
    simp only [PlusCatalogue.listed_append, PlusCatalogue.listed_dual]; exact ⟨hY, hY⟩)

/-! ## The constructions of the discs -/

theorem termFacts_cupBefore {X : Word} (hX : Cat.Listed X) (q : Word) {D : Disc Letter (Piece P)}
    (h : TermFacts Cat ws (Disc.term (plusKinds Cat ws) D)) :
    TermFacts Cat ws (Disc.term (plusKinds Cat ws) (.local q none (.disc (.bend X) (.disc D .nil)))) := by
  simp only [Disc.term, Body.term]
  exact termFacts_tensor (termFacts_cup hX) (termFacts_tensor h (termFacts_ident (by simp)))

theorem termFacts_cupAfter {X : Word} (hX : Cat.Listed X) (q : Word) {D : Disc Letter (Piece P)}
    (h : TermFacts Cat ws (Disc.term (plusKinds Cat ws) D)) :
    TermFacts Cat ws (Disc.term (plusKinds Cat ws) (.local q none (.disc D (.disc (.bend X) .nil)))) := by
  simp only [Disc.term, Body.term]
  exact termFacts_tensor h (termFacts_tensor (termFacts_cup hX) (termFacts_ident (by simp)))

/-- **A wrap (C2)** has the facts of its term when its port, its string and its crossings have them and the disc it
wraps has them. -/
theorem termFacts_wrap {p X : Word} {chi : Term Letter (Piece P)} {D : Disc Letter (Piece P)} (hp : Cat.Listed p)
    (hX : Cat.Listed X) (hc : TermFacts Cat ws chi) (hD : TermFacts Cat ws (Disc.term (plusKinds Cat ws) D)) :
    TermFacts Cat ws (Disc.term (plusKinds Cat ws) (.wrap p X chi D)) := by
  simp only [Disc.term]
  exact termFacts_comp (termFacts_tensor (termFacts_ident hp) (termFacts_cup hX))
    (termFacts_comp (termFacts_tensor hc (termFacts_ident (listed_dualStr hX)))
      (termFacts_tensor (termFacts_ident hX) (termFacts_tensor hD (termFacts_ident (listed_dualStr hX)))))

theorem termFacts_wrap_inv {p X : Word} {chi : Term Letter (Piece P)} {D : Disc Letter (Piece P)}
    (h : TermFacts Cat ws (Disc.term (plusKinds Cat ws) (.wrap p X chi D))) :
    Cat.Listed p ∧ Cat.Listed X ∧ TermFacts Cat ws chi ∧ TermFacts Cat ws (Disc.term (plusKinds Cat ws) D) := by
  simp only [Disc.term] at h
  obtain ⟨h1, h2⟩ := termFacts_comp_inv h (flatten_comp_tensor_ne _ _ _)
  obtain ⟨h11, -⟩ := termFacts_tensor_inv h1
  obtain ⟨h21, h22⟩ := termFacts_comp_inv h2 (flatten_tensor_ne _ _)
  obtain ⟨h211, -⟩ := termFacts_tensor_inv h21
  obtain ⟨h221, h222⟩ := termFacts_tensor_inv h22
  obtain ⟨h2221, -⟩ := termFacts_tensor_inv h222
  exact ⟨h11.ident_listed, h221.ident_listed, h211, h2221⟩

/-- **A pairing (C3)** has the facts of its term when the disc and the pairing have them and the rest of the front is on
listed letters. -/
theorem termFacts_pairing {D : Disc Letter (Piece P)} {L Y R : Word} {pp : Piece P}
    (hD : TermFacts Cat ws (Disc.term (plusKinds Cat ws) D)) (hL : Cat.Listed L) (hR : Cat.Listed R)
    (hp : TermFacts Cat ws (.atom pp)) :
    TermFacts Cat ws (Disc.term (plusKinds Cat ws) (.pairing D L Y R pp)) := by
  simp only [Disc.term]
  exact termFacts_comp hD (termFacts_tensor (termFacts_ident hL) (termFacts_tensor hp (termFacts_ident hR)))

theorem termFacts_pairing_inv {D : Disc Letter (Piece P)} {L Y R : Word} {pp : Piece P}
    (h : TermFacts Cat ws (Disc.term (plusKinds Cat ws) (.pairing D L Y R pp))) :
    TermFacts Cat ws (Disc.term (plusKinds Cat ws) D) ∧ Cat.Listed L ∧ Cat.Listed R ∧ TermFacts Cat ws (.atom pp) := by
  simp only [Disc.term] at h
  obtain ⟨h1, h2⟩ := termFacts_comp_inv h (flatten_tensor_ne _ _)
  obtain ⟨h21, h22⟩ := termFacts_tensor_inv h2
  obtain ⟨h221, h222⟩ := termFacts_tensor_inv h22
  exact ⟨h1, h21.ident_listed, h222.ident_listed, h221⟩

theorem termFacts_bendFront {q X : Word} {D : Disc Letter (Piece P)} (hq : Cat.Listed q) (hX : Cat.Listed X)
    (hD : TermFacts Cat ws (Disc.term (plusKinds Cat ws) D)) :
    TermFacts Cat ws (Disc.term (plusKinds Cat ws) (.bendFront q D X)) := by
  simp only [Disc.term]
  exact termFacts_comp (termFacts_tensor (termFacts_ident hq) (termFacts_cup hX))
    (termFacts_tensor hD (termFacts_ident (listed_dualStr hX)))

theorem termFacts_bendFront_inv {q X : Word} {D : Disc Letter (Piece P)}
    (h : TermFacts Cat ws (Disc.term (plusKinds Cat ws) (.bendFront q D X))) :
    Cat.Listed q ∧ Cat.Listed X ∧ TermFacts Cat ws (Disc.term (plusKinds Cat ws) D) := by
  simp only [Disc.term] at h
  obtain ⟨h1, h2⟩ := termFacts_comp_inv h (flatten_tensor_ne _ _)
  obtain ⟨h11, h12⟩ := termFacts_tensor_inv h1
  obtain ⟨h21, -⟩ := termFacts_tensor_inv h2
  exact ⟨h11.ident_listed, listed_of_cup h12, h21⟩

theorem termFacts_local {q : Word} {lam : Option (Term Letter (Piece P))} {b b' : Body Letter (Piece P)}
    (h : TermFacts Cat ws (Disc.term (plusKinds Cat ws) (.local q lam b)))
    (hb : TermFacts Cat ws (Body.term (plusKinds Cat ws) b) → TermFacts Cat ws (Body.term (plusKinds Cat ws) b')) :
    TermFacts Cat ws (Disc.term (plusKinds Cat ws) (.local q lam b')) := by
  cases lam with
  | none => simp only [Disc.term] at h ⊢; exact hb h
  | some l =>
      simp only [Disc.term] at h ⊢
      obtain ⟨h1, h2⟩ := termFacts_comp_inv h (flatten_body_ne b)
      exact termFacts_comp h1 (hb h2)

/-! ## A cup in a front -/

section Insert

variable {X : Word} (hX : Cat.Listed X)
include hX

mutual
/-- **The cup of a string of listed letters placed in the front of a disc** keeps the facts of its term. -/
theorem termFacts_insertCup : ∀ (d : Disc Letter (Piece P)) (n : ℕ),
    TermFacts Cat ws (Disc.term (plusKinds Cat ws) d) →
      TermFacts Cat ws (Disc.term (plusKinds Cat ws) (d.insertCup (plusKinds Cat ws) n X))
  | .local q lam b, n, h => by
      simp only [Disc.insertCup]
      split_ifs
      · exact termFacts_cupBefore hX q h
      · exact termFacts_cupAfter hX q h
      · exact termFacts_local h (termFacts_body_insertCup b n)
  | .wrap q Y chi d, n, h => by
      simp only [Disc.insertCup]
      split_ifs
      · exact termFacts_cupBefore hX q h
      · exact termFacts_cupAfter hX q h
      · obtain ⟨h1, h2, h3, h4⟩ := termFacts_wrap_inv h
        exact termFacts_wrap h1 h2 h3 (termFacts_insertCup d _ h4)
  | .bend Y, n, h => by
      simp only [Disc.insertCup]
      split_ifs
      · exact termFacts_cupBefore hX [] h
      · exact termFacts_cupAfter hX [] h
      · have hY : Cat.Listed Y := listed_of_cup (by simpa only [Disc.term] using h)
        exact termFacts_wrap (by simp) hY (termFacts_ident hY) (by simpa only [Disc.term] using termFacts_cup hX)
  | .pairing d L Y R pp, n, h => by
      simp only [Disc.insertCup]
      obtain ⟨h1, h2, h3, h4⟩ := termFacts_pairing_inv h
      split_ifs
      · exact termFacts_cupBefore hX _ h
      · exact termFacts_cupAfter hX _ h
      · exact termFacts_pairing (termFacts_insertCup d n h1) (listed_insert h2 hX n) h3 h4
      · exact termFacts_pairing (termFacts_insertCup d _ h1) h2 (listed_insert h3 hX _) h4
  | .bendFront q d Y, n, h => by
      simp only [Disc.insertCup]
      split_ifs
      · exact termFacts_cupBefore hX q h
      · exact termFacts_cupAfter hX q h
      · obtain ⟨h1, h2, h3⟩ := termFacts_bendFront_inv h
        exact termFacts_bendFront h1 h2 (termFacts_insertCup d n h3)

/-- The cup of a string of listed letters placed in the front of a construction (C1) keeps the facts of its term. -/
theorem termFacts_body_insertCup : ∀ (b : Body Letter (Piece P)) (n : ℕ),
    TermFacts Cat ws (Body.term (plusKinds Cat ws) b) →
      TermFacts Cat ws (Body.term (plusKinds Cat ws) (b.insertCup (plusKinds Cat ws) n X))
  | .nil, n, _ => by
      simp only [Body.insertCup, Body.term, Disc.term]
      exact termFacts_tensor (termFacts_cup hX) (termFacts_ident (by simp))
  | .disc d r, n, h => by
      simp only [Body.insertCup]
      simp only [Body.term] at h
      obtain ⟨h1, h2⟩ := termFacts_tensor_inv h
      split_ifs
      · simp only [Body.term]; exact termFacts_tensor (termFacts_insertCup d n h1) h2
      · simp only [Body.term]; exact termFacts_tensor h1 (termFacts_body_insertCup r _ h2)
  | .leg w r, n, h => by
      simp only [Body.insertCup]
      simp only [Body.term] at h
      obtain ⟨h1, h2⟩ := termFacts_tensor_inv h
      have hw := h1.ident_listed
      split_ifs
      · simp only [Body.term, Disc.term]
        exact termFacts_tensor (termFacts_ident (listed_take hw n))
          (termFacts_tensor (termFacts_cup hX) (termFacts_tensor (termFacts_ident (listed_drop hw n)) h2))
      · simp only [Body.term]; exact termFacts_tensor h1 (termFacts_body_insertCup r _ h2)
end

end Insert

/-- **The cups of the blocks of a string placed in the front of a disc**, nested, keep the facts of its term. -/
theorem termFacts_insertCups : ∀ (Xs : List Word) (d : Disc Letter (Piece P)) (n : ℕ), (∀ X ∈ Xs, Cat.Listed X) →
    TermFacts Cat ws (Disc.term (plusKinds Cat ws) d) →
      TermFacts Cat ws (Disc.term (plusKinds Cat ws) (d.insertCups (plusKinds Cat ws) n Xs))
  | [], d, n, _, h => h
  | X :: Xs, d, n, hXs, h => by
      simp only [Disc.insertCups]
      exact termFacts_insertCups Xs _ _ (fun Y hY => hXs Y (List.mem_cons_of_mem _ hY))
        (termFacts_insertCup (hXs X List.mem_cons_self) d n h)

private theorem listed_flatW (w : Word) : Cat.Listed (Cat.flatW w) := flatW_in_letters Cat w

theorem listed_oflat (q : ℕ) (b : Bool) : Cat.Listed (oflat Cat ws q b) := by
  unfold oflat
  split
  · simpa using listed_flatW (Cat := Cat) (ws.word q)
  · exact listed_flatW _

theorem listed_cupBlocks (p : ℕ) (G : List ℕ) : ∀ X ∈ cupBlocks Cat ws p G, Cat.Listed X := by
  intro X hX
  simp only [cupBlocks, List.mem_map] at hX
  obtain ⟨r, -, rfl⟩ := hX
  exact listed_oflat _ _

private theorem listed_discLetters (hL : Cat.WordsListed ws) (l : List Item) : Cat.Listed (discLetters Cat ws l) := by
  intro a ha
  simp only [discLetters, PlusCatalogue.pws, List.mem_flatMap] at ha
  obtain ⟨q, -, hq⟩ := ha
  exact PlusCatalogue.portWordAt_listed hL q a hq

/-! ## The nodes -/

private theorem nodeFacts_discParts {Δ : Disc Letter (Piece P)} (h : TermFacts Cat ws (Disc.term (plusKinds Cat ws) Δ)) :
    NodeFacts Cat ws (discParts Δ) := by
  refine ⟨nodeBlocks_discParts Cat ws h.1, fun Δ' h' => ?_, fun b h' => ?_, fun t h' => ?_⟩
  · simp only [discParts, Option.some.injEq] at h'; subst h'; exact h.2
  · simp only [discParts, Option.some.injEq] at h'; subst h'
    exact atomShapes_tensor Cat ws h.2 (atomShapes_ident Cat ws (by simp))
  · simp [discParts] at h'

theorem NodeFacts.disc {np : NodeParts P} (h : NodeFacts Cat ws np) {Δ : Disc Letter (Piece P)}
    (hΔ : np.disc = some Δ) : TermFacts Cat ws (Disc.term (plusKinds Cat ws) Δ) :=
  ⟨h.1.1 Δ hΔ, h.2.1 Δ hΔ⟩

theorem NodeFacts.port {np : NodeParts P} (h : NodeFacts Cat ws np) {t : Term Letter (Piece P)}
    (ht : np.port = some t) : TermFacts Cat ws t :=
  ⟨h.1.2.2 t ht, h.2.2.2 t ht⟩

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P) (i : ℕ)

/-- **The parts of a node that places a cup in a front** have their blocks and their shapes when those of the node it
acts on have them. -/
theorem nodeFacts_placeCup (henv : ∀ j, NodeFacts Cat ws (env j)) (p a n : ℕ) :
    NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i (.placeCup p a n)) := by
  simp only [nodeParts]
  split
  · rename_i c _
    have hD : ∀ Δ, (env a).disc.map (fun da => da.insertCups (plusKinds Cat ws) (discLetters Cat ws c.1).length
        (cupBlocks Cat ws p G)) = some Δ → TermFacts Cat ws (Disc.term (plusKinds Cat ws) Δ) := by
      intro Δ hΔ
      simp only [Option.map_eq_some_iff] at hΔ
      obtain ⟨da, hda, rfl⟩ := hΔ
      exact termFacts_insertCups _ da _ (listed_cupBlocks p G) ((henv a).disc hda)
    have hB : ∀ b, (env a).disc.map (fun da => Body.disc (da.insertCups (plusKinds Cat ws)
        (discLetters Cat ws c.1).length (cupBlocks Cat ws p G)) .nil) = some b →
        TermFacts Cat ws (Body.term (plusKinds Cat ws) b) := by
      intro b hb
      simp only [Option.map_eq_some_iff] at hb
      obtain ⟨da, hda, rfl⟩ := hb
      simp only [Body.term]
      exact termFacts_tensor (hD _ (by simp [hda])) (termFacts_ident (by simp))
    have hP : ∀ t', ((env a).port.bind fun t => portCup Cat ws t (discLetters Cat ws c.1).length
        (Cat.flatW (ws.word p))) = some t' → TermFacts Cat ws t' := by
      intro t' ht'
      simp only [Option.bind_eq_some_iff] at ht'
      obtain ⟨t, ht, hc⟩ := ht'
      cases t with
      | ident w =>
          simp only [portCup, Option.some.injEq] at hc; subst hc
          have hw := ((henv a).port ht).ident_listed
          exact termFacts_tensor (termFacts_ident (listed_take hw _))
            (termFacts_tensor (termFacts_cup (listed_flatW _)) (termFacts_ident (listed_drop hw _)))
      | atom _ => simp [portCup] at hc
      | comp _ _ => simp [portCup] at hc
      | tensor _ _ => simp [portCup] at hc
    exact ⟨⟨fun Δ h => (hD Δ h).1, fun b h => (hB b h).1, fun t h => (hP t h).1⟩,
      fun Δ h => (hD Δ h).2, fun b h => (hB b h).2, fun t h => (hP t h).2⟩
  · exact nodeFacts_none Cat ws

/-- The wraps of a disc by the duals of the factors of a list of items keep the facts of its term. -/
theorem termFacts_wrapItems (hL : Cat.WordsListed ws) : ∀ (Δ : Disc Letter (Piece P)) (items : List Item),
    TermFacts Cat ws (Disc.term (plusKinds Cat ws) Δ) →
      TermFacts Cat ws (Disc.term (plusKinds Cat ws) (wrapItems Cat ws Δ items))
  | Δ, [], h => h
  | Δ, it :: rest, h => by
      simp only [wrapItems]
      have hX : Cat.Listed (WordNode.dualWord (discLetters Cat ws [it])) := by
        simpa using listed_discLetters hL [it]
      exact termFacts_wrapItems hL _ rest (termFacts_wrap (by simp) hX (termFacts_ident hX) h)

/-- **The parts of a rotation** have their blocks and their shapes when those of the node it rotates have them. -/
theorem nodeFacts_rotate (hL : Cat.WordsListed ws) (henv : ∀ j, NodeFacts Cat ws (env j)) (a k : ℕ) :
    NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i (.rotate a k)) := by
  simp only [nodeParts]
  split
  · rename_i da c hda _
    have hY := listed_discLetters hL c.1
    refine nodeFacts_discParts (termFacts_pairing (termFacts_wrapItems hL da c.1 ((henv a).disc hda)) (by simp)
      (by simp only [PlusCatalogue.listed_append]; exact ⟨listed_discLetters hL c.2, hY⟩) ?_)
    exact termFacts_rotPairing hY
  · exact nodeFacts_none Cat ws

/-- **The parts of a closing** have their blocks and their shapes when those of the node it closes have them. -/
theorem nodeFacts_close (hL : Cat.WordsListed ws) (henv : ∀ j, NodeFacts Cat ws (env j)) (a n p : ℕ) :
    NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i (.close a n p)) := by
  simp only [nodeParts]
  split
  · rename_i da cd hda _
    have hY := listed_flatW (Cat := Cat) (ws.word p)
    refine nodeFacts_discParts (termFacts_pairing ((henv a).disc hda) (listed_discLetters hL _)
      (listed_discLetters hL _) ?_)
    exact termFacts_closePairing _ hY
  · exact nodeFacts_none Cat ws

end SymPlGH.Paper.Section14Composite
