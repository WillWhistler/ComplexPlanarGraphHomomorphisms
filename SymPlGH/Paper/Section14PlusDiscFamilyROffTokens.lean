module

public import SymPlGH.Paper.Section14PlusDiscFamilyROffFrame

/-! Reading a symbolic disc from right to left leaves its frame on the stack. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {H : Type} [Group H] {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    (pm dm : List SItem → H) (l : List SItem → Bool)

private theorem rOff_fold_cons (a : DTok P) (ts : List (DTok P)) (s : ROffState H) :
    ((a :: ts).map (rOffTok pm dm l)).reverse.foldl rOffStep s =
      rOffStep ((ts.map (rOffTok pm dm l)).reverse.foldl rOffStep s) (rOffTok pm dm l a) := by
  rw [List.map_cons, List.reverse_cons, List.foldl_append]
  rfl

private theorem rOff_fold_append (ts us : List (DTok P)) (s : ROffState H) :
    ((ts ++ us).map (rOffTok pm dm l)).reverse.foldl rOffStep s =
      (ts.map (rOffTok pm dm l)).reverse.foldl rOffStep
        ((us.map (rOffTok pm dm l)).reverse.foldl rOffStep s) := by
  rw [List.map_append, List.reverse_append, List.foldl_append]

/-- A composite has no disc positions of its own and leaves the stack unchanged. -/
theorem rOffTokens_term : ∀ (t : STerm P) (s : ROffState H),
    ((Term.stoks t).map (rOffTok pm dm l)).reverse.foldl rOffStep s = s
  | .atom _, s => by rw [Term.stoks]; rfl
  | .ident _, s => by rw [Term.stoks]; rfl
  | .comp f g, s => by
    rw [Term.stoks, rOff_fold_cons, rOff_fold_append, rOffTokens_term g, rOffTokens_term f]
    rfl
  | .tensor f g, s => by
    rw [Term.stoks, rOff_fold_cons, rOff_fold_append, rOffTokens_term g, rOffTokens_term f]
    rfl

variable (leaf : SDisc P → Bool)

mutual
/-- A disc contributes its recursively defined frame above an arbitrary initial stack. -/
theorem rOffTokens_disc (hl : ∀ (d : SDisc P) L Y R a, leaf (.pairing d L Y R a) = l Y) :
    ∀ (d : SDisc P) (s : ROffState H),
    ((Disc.stoks Cat ws d).map (rOffTok pm dm l)).reverse.foldl rOffStep s =
      rOffDisc pm dm leaf d :: s
  | .local p none b, s => by
    rw [Disc.stoks, rOff_fold_cons, rOffTokens_body hl b, rOffDisc]
    rfl
  | .local p (some t) b, s => by
    rw [Disc.stoks, rOff_fold_cons, rOff_fold_append, rOffTokens_term, rOffTokens_body hl b, rOffDisc]
    rfl
  | .wrap p X chi d, s => by
    rw [Disc.stoks, rOff_fold_cons, rOff_fold_append, rOffTokens_term, rOffTokens_disc hl d, rOffDisc]
    rfl
  | .bend X, s => by rw [Disc.stoks, rOffDisc]; rfl
  | .pairing d L Y R a, s => by
    rw [Disc.stoks, rOff_fold_cons, rOffTokens_disc hl d, rOffDisc, hl]
    rfl
  | .bendFront p d X, s => by
    rw [Disc.stoks, rOff_fold_cons, rOffTokens_disc hl d, rOffDisc]
    rfl

/-- For a juxtaposition the right hand body is read first, leaving its frame
below that of the disc when the two are combined. -/
theorem rOffTokens_body (hl : ∀ (d : SDisc P) L Y R a, leaf (.pairing d L Y R a) = l Y) :
    ∀ (b : SBody P) (s : ROffState H),
    ((Body.stoks Cat ws b).map (rOffTok pm dm l)).reverse.foldl rOffStep s =
      rOffBody pm dm leaf b :: s
  | .nil, s => by rw [Body.stoks, rOffBody]; rfl
  | .disc d r, s => by
    rw [Body.stoks, rOff_fold_cons, rOff_fold_append, rOffTokens_body hl r, rOffTokens_disc hl d, rOffBody]
    rfl
  | .leg w r, s => by
    rw [Body.stoks, rOff_fold_cons, rOffTokens_body hl r, rOffBody]
    rfl
end


end SymPlGH.Paper.Section14Record
