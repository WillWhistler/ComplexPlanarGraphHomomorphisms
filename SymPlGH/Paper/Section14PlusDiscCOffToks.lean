module

public import SymPlGH.Paper.Section14PlusDiscCOff
public import SymPlGH.Paper.Section14PlusDiscFamilyTokens

/-!
# The operations of the coordinates of a disc, from the tokens of a symbolic disc (proof of Lemma 14.36)

The operations leaving the table of the term of a disc (`coDOps`) are read off the tokens of a symbolic disc that spells
it (`Disc.stoks`), one token at a time, right to left (`coTokOps`, `coOpsOf`): every token gives the operations of its
own construction, with the numbers of labels of its identities, of its cups and of its part computed from its strings
and its part. A token is read with one bit: the bits of the tokens are those of the parts of the disc it spells
(`Disc.coBits`), so that parts written alike symbolically may have different numbers of labels.

* `coTokOps`, `coOpsOf`: the operations of a token and of a list of tokens;
* `Term.coBits`, `Disc.coBits`, `Body.coBits`: the bits of the tokens of a disc;
* `coOpsOf_disc`: **the operations read off the tokens of a symbolic disc are the operations of the disc it spells**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct

/-! ## The operations of a token -/

section Ops

variable {P : PlusData} (iS dS cS : List SItem → ℕ) (aT : Option (SPiece P) → Bool → ℕ)

/-- **The operations of one token**, with its bit: those of its construction, with the numbers of labels of the
identities of its strings (`iS`, `dS` for a dual string), of the cups of its strings (`cS`) and of its part (`aT`). -/
def coTokOps (t : DTok P × Bool) : List COffOp :=
  let w := t.1.2.1
  if t.1.1 = 1 then [coCompOp]
  else if t.1.1 = 2 then coWrapOps (iS (w.getD 0 [])) (cS (w.getD 1 [])) (dS (w.getD 1 [])) (iS (w.getD 1 []))
  else if t.1.1 = 3 then [coPush (cS (w.getD 1 []))]
  else if t.1.1 = 4 then coPairOps (iS (w.getD 1 [])) (aT t.1.2.2.1 t.2) (iS (w.getD 3 []))
  else if t.1.1 = 5 then coBendFrontOps (iS (w.getD 0 [])) (cS (w.getD 1 [])) (dS (w.getD 1 []))
  else if t.1.1 = 6 then [coPush (iS [])]
  else if t.1.1 = 7 then [coTensOp]
  else if t.1.1 = 8 then [coPush (iS (w.getD 0 [])), coTensOp]
  else if t.1.1 = 9 then [coPush (aT t.1.2.2.1 t.2)]
  else if t.1.1 = 10 then [coPush (iS (w.getD 0 []))]
  else if t.1.1 = 11 then [coCompOp]
  else if t.1.1 = 12 then [coTensOp]
  else []

/-- **The operations of a list of tokens with their bits**, read right to left. -/
def coOpsOf (ts : List (DTok P)) (bs : List Bool) : List COffOp :=
  ((ts.zip bs).reverse.flatMap (coTokOps iS dS cS aT))

theorem coOpsOf_cons (t : DTok P) (b : Bool) (ts : List (DTok P)) (bs : List Bool) :
    coOpsOf iS dS cS aT (t :: ts) (b :: bs) = coOpsOf iS dS cS aT ts bs ++ coTokOps iS dS cS aT (t, b) := by
  simp [coOpsOf, List.flatMap_append]

theorem coOpsOf_append {ts us : List (DTok P)} {bs cs : List Bool} (h : ts.length = bs.length) :
    coOpsOf iS dS cS aT (ts ++ us) (bs ++ cs) = coOpsOf iS dS cS aT us cs ++ coOpsOf iS dS cS aT ts bs := by
  simp [coOpsOf, List.zip_append h, List.flatMap_append]

end Ops

/-! ## The bits of the tokens of a disc -/

section Bits

variable {W A : Type} (pb : A → Bool)

/-- The bits of the tokens of a composite: the bit of its part at an atom. -/
def Term.coBits : Term W A → List Bool
  | .atom a => [pb a]
  | .ident _ => [false]
  | .comp f g => false :: (Term.coBits f ++ Term.coBits g)
  | .tensor f g => false :: (Term.coBits f ++ Term.coBits g)

mutual
/-- **The bits of the tokens of a disc**, in the order of its tokens: the bit of its part at a pairing. -/
def Disc.coBits : Disc W A → List Bool
  | .local _ none b => false :: Body.coBits b
  | .local _ (some l) b => false :: (Term.coBits pb l ++ Body.coBits b)
  | .wrap _ _ chi d => false :: (Term.coBits pb chi ++ Disc.coBits d)
  | .bend _ => [false]
  | .pairing d _ _ _ a => pb a :: Disc.coBits d
  | .bendFront _ d _ => false :: Disc.coBits d

/-- The bits of the tokens of a construction (C1). -/
def Body.coBits : Body W A → List Bool
  | .nil => [false]
  | .disc d r => false :: (Disc.coBits d ++ Body.coBits r)
  | .leg _ r => false :: Body.coBits r
end

end Bits

/-! ## The operations of the tokens of a symbolic disc -/

section Rel

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (iS dS cS : List SItem → ℕ) (aT : Option (SPiece P) → Bool → ℕ)
  (aR : Section14Composite.Piece P → ℕ) (iR : Word → ℕ) (pb : Section14Composite.Piece P → Bool)
  {RA RL : SPiece P → Section14Composite.Piece P → Prop}


theorem coOpsOf_term (hA : ∀ sp p, RA sp p → aT (some sp) (pb p) = aR p)
    (hi : ∀ w, iS w = iR (spellW Cat ws w)) :
    ∀ (l : STerm P) (l' : Term Letter (Section14Composite.Piece P)), TermRel (spellW Cat ws) RA l l' →
      (Term.stoks l).length = (Term.coBits pb l').length ∧
        coOpsOf iS dS cS aT (Term.stoks l) (Term.coBits pb l') = coTOps aR iR l'
  | .atom a, .atom a', h => by
      refine ⟨rfl, ?_⟩
      simp only [Term.stoks, Term.coBits, coOpsOf, List.zip_cons_cons, List.zip_nil_left, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, coTOps]
      simp [coTokOps, hA a a' h]
  | .ident w, .ident w', h => by
      refine ⟨rfl, ?_⟩
      simp only [Term.stoks, Term.coBits, coOpsOf, List.zip_cons_cons, List.zip_nil_left, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, coTOps]
      have hw : spellW Cat ws w = w' := h
      simp [coTokOps, hi, hw]
  | .comp f g, .comp f' g', h => by
      obtain ⟨lf, ef⟩ := coOpsOf_term hA hi f f' h.1
      obtain ⟨lg, eg⟩ := coOpsOf_term hA hi g g' h.2
      refine ⟨by simp [Term.stoks, Term.coBits, lf, lg], ?_⟩
      rw [Term.stoks, Term.coBits, coOpsOf_cons, coOpsOf_append _ _ _ _ lf, ef, eg, coTOps]
      simp [coTokOps]
  | .tensor f g, .tensor f' g', h => by
      obtain ⟨lf, ef⟩ := coOpsOf_term hA hi f f' h.1
      obtain ⟨lg, eg⟩ := coOpsOf_term hA hi g g' h.2
      refine ⟨by simp [Term.stoks, Term.coBits, lf, lg], ?_⟩
      rw [Term.stoks, Term.coBits, coOpsOf_cons, coOpsOf_append _ _ _ _ lf, ef, eg, coTOps]
      simp [coTokOps]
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

variable (hA : ∀ sp p, RA sp p → aT (some sp) (pb p) = aR p) (hL : ∀ sp p, RL sp p → aT (some sp) (pb p) = aR p)
  (hi : ∀ w, iS w = iR (spellW Cat ws w)) (hd : ∀ X, dS X = iR (dualStr (plusKinds Cat ws) (spellW Cat ws X)))
  (hc : ∀ X, cS X = aR ((plusKinds Cat ws).cup (spellW Cat ws X)))

include hA hL hi hd hc in
mutual
/-- **The operations read off the tokens of a symbolic disc, with the bits of the disc it spells, are the operations
of the disc it spells.** -/
theorem coOpsOf_disc : ∀ (d : SDisc P) (d' : Disc Letter (Section14Composite.Piece P)),
    DiscRel (spellW Cat ws) RA RL d d' →
      (Disc.stoks Cat ws d).length = (Disc.coBits pb d').length ∧
        coOpsOf iS dS cS aT (Disc.stoks Cat ws d) (Disc.coBits pb d') = coDOps (plusKinds Cat ws) aR iR d'
  | .local _ none b, .local _ none b', h => by
      obtain ⟨lb, eb⟩ := coOpsOf_body b b' h.2
      refine ⟨by simp [Disc.stoks, Disc.coBits, lb], ?_⟩
      rw [Disc.stoks, Disc.coBits, coOpsOf_cons, eb, coDOps]
      simp [coTokOps]
  | .local _ (some l) b, .local _ (some l') b', h => by
      obtain ⟨ll, el⟩ := coOpsOf_term Cat ws iS dS cS aT aR iR pb hL hi l l' h.2.1
      obtain ⟨lb, eb⟩ := coOpsOf_body b b' h.2.2
      refine ⟨by simp [Disc.stoks, Disc.coBits, ll, lb], ?_⟩
      rw [Disc.stoks, Disc.coBits, coOpsOf_cons, coOpsOf_append _ _ _ _ ll, el, eb, coDOps]
      simp [coTokOps]
  | .wrap p X chi d, .wrap p' X' chi' d', h => by
      obtain ⟨hp, hX, hchi, hdd⟩ := h
      obtain ⟨lc, ec⟩ := coOpsOf_term Cat ws iS dS cS aT aR iR pb hA hi chi chi' hchi
      obtain ⟨ld, ed⟩ := coOpsOf_disc d d' hdd
      refine ⟨by simp [Disc.stoks, Disc.coBits, lc, ld], ?_⟩
      rw [Disc.stoks, Disc.coBits, coOpsOf_cons, coOpsOf_append _ _ _ _ lc, ec, ed, coDOps]
      simp [coTokOps, hi, hd, hc, hp, hX]
  | .bend X, .bend X', h => by
      refine ⟨rfl, ?_⟩
      have hX : spellW Cat ws X = X' := h
      simp [Disc.stoks, Disc.coBits, coOpsOf, coDOps, coTokOps, hc, hX]
  | .pairing d L Y R a, .pairing d' L' Y' R' a', h => by
      obtain ⟨hdd, hL', -, hR', ha⟩ := h
      obtain ⟨ld, ed⟩ := coOpsOf_disc d d' hdd
      refine ⟨by simp [Disc.stoks, Disc.coBits, ld], ?_⟩
      rw [Disc.stoks, Disc.coBits, coOpsOf_cons, ed, coDOps]
      simp [coTokOps, hi, hL', hR', hA a a' ha]
  | .bendFront p d X, .bendFront p' d' X', h => by
      obtain ⟨hp, hdd, hX⟩ := h
      obtain ⟨ld, ed⟩ := coOpsOf_disc d d' hdd
      refine ⟨by simp [Disc.stoks, Disc.coBits, ld], ?_⟩
      rw [Disc.stoks, Disc.coBits, coOpsOf_cons, ed, coDOps]
      simp [coTokOps, hi, hd, hc, hp, hX]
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

/-- The operations read off the tokens of a symbolic construction (C1) are those of the construction it spells. -/
theorem coOpsOf_body : ∀ (b : SBody P) (b' : Body Letter (Section14Composite.Piece P)),
    BodyRel (spellW Cat ws) RA RL b b' →
      (Body.stoks Cat ws b).length = (Body.coBits pb b').length ∧
        coOpsOf iS dS cS aT (Body.stoks Cat ws b) (Body.coBits pb b') = coBOps (plusKinds Cat ws) aR iR b'
  | .nil, .nil, _ => by
      refine ⟨rfl, ?_⟩
      simp [Body.stoks, Body.coBits, coOpsOf, coBOps, coTokOps, hi, spellW_nil]
  | .disc d r, .disc d' r', h => by
      obtain ⟨ld, ed⟩ := coOpsOf_disc d d' h.1
      obtain ⟨lr, er⟩ := coOpsOf_body r r' h.2
      refine ⟨by simp [Body.stoks, Body.coBits, ld, lr], ?_⟩
      rw [Body.stoks, Body.coBits, coOpsOf_cons, coOpsOf_append _ _ _ _ ld, ed, er, coBOps]
      simp [coTokOps]
  | .leg w r, .leg w' r', h => by
      obtain ⟨hw, hr⟩ := h
      obtain ⟨lr, er⟩ := coOpsOf_body r r' hr
      refine ⟨by simp [Body.stoks, Body.coBits, lr], ?_⟩
      rw [Body.stoks, Body.coBits, coOpsOf_cons, er, coBOps]
      simp [coTokOps, hi, hw]
  | .nil, .disc _ _, h => h.elim
  | .nil, .leg _ _, h => h.elim
  | .disc _ _, .nil, h => h.elim
  | .disc _ _, .leg _ _, h => h.elim
  | .leg _ _, .nil, h => h.elim
  | .leg _ _, .disc _ _, h => h.elim
end

end Rel

end SymPlGH.Paper.Section14Record
