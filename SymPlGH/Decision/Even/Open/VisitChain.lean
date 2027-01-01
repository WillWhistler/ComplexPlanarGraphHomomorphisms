module

public import SymPlGH.Decision.Even.Open.StateVertCups

/-!
# Visits along a host, read in the white faces

Theorem 14.10 (the transferred host visit is expanded down to its leaves by Lemma 14.7), read on the white
faces of an open state. Along an edge of the host the visits follow each other in the
white face across the edge: each visit reads its entering side, its own legs and its leaving side, and the leaving side
of each visit is joined to the entering side of the next by a cup (`cupsIn_visits`). A white face reads its white
corners and the fringe intervals of its edges alternately. With each white corner cut into a start, a middle and an
end, the reading of the face is a rotation of the run of its units (`Deco.reading_units`): the middle and the end of a
white corner, the fringe interval of the next edge, and the start of the next white corner. A change of the units by
cups changes the run by the same cups (`runOf_cupsIn`).

* `visitsLegs`, `visitsOld`, `visitsCups`, `cupsIn_visits`: consecutive visits joined by cups.
* `runOf`, `Deco.chain_eq_runOf`, `runOf_append`, `runOf_cupsIn`: runs of units against the walk.
* `Deco.unit`, `Deco.chain_units`, `Deco.reading_units`: the reading of a white face as a rotation of its units.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ### Consecutive visits joined by cups -/

/-- The legs of a run of visits: of each visit its entering side, its own legs and its leaving side. -/
def visitsLegs (zs : List (List ℕ × List ℕ × List ℕ)) : List ℕ := zs.flatMap fun z => z.1 ++ z.2.1 ++ z.2.2

/-- The cups of a run of visits: the leaving side of each visit with the entering side of the next, reversed. -/
def visitsCups : List (List ℕ × List ℕ × List ℕ) → List (List ℕ × List ℕ)
  | [] => []
  | [_] => []
  | z :: z' :: zs => (z.2.2, z'.1.reverse) :: visitsCups (z' :: zs)

/-- The legs of a run of visits after the entering side of the first, without the cups: the own legs of each and the
leaving side of the last. -/
def visitsTail : List (List ℕ × List ℕ × List ℕ) → List ℕ
  | [] => []
  | [z] => z.2.1 ++ z.2.2
  | z :: z' :: zs => z.2.1 ++ visitsTail (z' :: zs)

/-- **The legs of a run of visits without the cups**: the entering side of the first, the own legs of all, the leaving
side of the last. -/
def visitsOld : List (List ℕ × List ℕ × List ℕ) → List ℕ
  | [] => []
  | z :: zs => z.1 ++ visitsTail (z :: zs)

/-- The tail of a nonempty visit list carries its cups inside the legs. -/
theorem cupsIn_visitsTail : ∀ (z : List ℕ × List ℕ × List ℕ) (zs : List (List ℕ × List ℕ × List ℕ)),
    CupsIn ((visitsTail (z :: zs)).map Sum.inl) ((z.2.1 ++ z.2.2 ++ visitsLegs zs).map Sum.inl)
      (visitsCups (z :: zs))
  | z, [] => by
      simpa [visitsTail, visitsLegs, visitsCups] using CupsIn.refl ((z.2.1 ++ z.2.2).map Sum.inl)
  | z, z' :: zs => by
      have key := (CupsIn.refl (z.2.1.map Sum.inl)).append (CupsIn.cup z.2.2 z'.1.reverse (cupsIn_visitsTail z' zs))
      simpa [visitsTail, visitsCups, visitsLegs, List.reverse_reverse, List.append_assoc] using key

/-- **Consecutive visits joined by cups**: the legs of a run of visits are the legs without the cups, with the leaving
side of each visit and the entering side of the next inserted as one block. -/
theorem cupsIn_visits : ∀ zs : List (List ℕ × List ℕ × List ℕ),
    CupsIn ((visitsOld zs).map Sum.inl) ((visitsLegs zs).map Sum.inl) (visitsCups zs)
  | [] => CupsIn.nil
  | z :: zs => by
      have key := (CupsIn.refl (z.1.map Sum.inl)).append (cupsIn_visitsTail z zs)
      simpa [visitsOld, visitsLegs, List.append_assoc] using key

/-- The cup between the last visit of one run and the first visit of the next. -/
def visitsBridge (zs zs' : List (List ℕ × List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  match zs.getLast?, zs'.head? with
  | some z, some z' => [(z.2.2, z'.1.reverse)]
  | _, _ => []

/-- **The cups of two runs of visits**: those of each run and the cup between them. -/
theorem visitsCups_append : ∀ (zs zs' : List (List ℕ × List ℕ × List ℕ)),
    visitsCups (zs ++ zs') = visitsCups zs ++ visitsBridge zs zs' ++ visitsCups zs'
  | [], zs' => by simp [visitsCups, visitsBridge]
  | [z], [] => by simp [visitsCups, visitsBridge]
  | [z], z' :: zs' => by simp [visitsCups, visitsBridge]
  | z :: z₁ :: zs, zs' => by
      have ih := visitsCups_append (z₁ :: zs) zs'
      have hb : visitsBridge (z :: z₁ :: zs) zs' = visitsBridge (z₁ :: zs) zs' := by
        simp only [visitsBridge, List.getLast?_cons_cons]
      show (z.2.2, z₁.1.reverse) :: visitsCups ((z₁ :: zs) ++ zs') =
        (z.2.2, z₁.1.reverse) :: visitsCups (z₁ :: zs) ++ visitsBridge (z :: z₁ :: zs) zs' ++ visitsCups zs'
      rw [ih, hb]
      rfl

/-- The leaving side of the last visit of a run takes part in no cup. -/
theorem visitsCups_last (x a y y' : List ℕ) : ∀ zs : List (List ℕ × List ℕ × List ℕ),
    visitsCups (zs ++ [(x, a, y)]) = visitsCups (zs ++ [(x, a, y')])
  | [] => rfl
  | [z] => rfl
  | z :: z₁ :: zs => by
      have ih := visitsCups_last x a y y' (z₁ :: zs)
      show (z.2.2, z₁.1.reverse) :: visitsCups ((z₁ :: zs) ++ [(x, a, y)]) =
        (z.2.2, z₁.1.reverse) :: visitsCups ((z₁ :: zs) ++ [(x, a, y')])
      rw [ih]

/-- A cup of a run of visits joins the leaving side of a visit to the entering side of a later one. -/
theorem mem_visitsCups {p : List ℕ × List ℕ} : ∀ {zs : List (List ℕ × List ℕ × List ℕ)}, p ∈ visitsCups zs →
    ∃ z ∈ zs.dropLast, ∃ z' ∈ zs.tail, p = (z.2.2, z'.1.reverse)
  | [], h => absurd h List.not_mem_nil
  | [_], h => absurd h List.not_mem_nil
  | z :: z₁ :: zs, h => by
      simp only [visitsCups, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨z, by simp, z₁, by simp, rfl⟩
      · obtain ⟨u, hu, u', hu', rfl⟩ := mem_visitsCups h
        refine ⟨u, ?_, u', ?_, rfl⟩
        · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hu
        · exact List.mem_cons_of_mem _ hu'

/-! ### Runs of units against the walk -/

section Runs

variable {D : Type}

/-- **A run of units against the walk**: the unit of each dart with the dart before it, `p` before the first; the run
reads the last dart first. -/
def runOf (f : D → D → List Item) : D → List D → List Item
  | _, [] => []
  | p, w :: ws => runOf f w ws ++ f w p

/-- The run along no darts is empty. -/
theorem runOf_nil (f : D → D → List Item) (p : D) : runOf f p [] = [] := rfl

/-- The run along darts with a head is the run of the rest followed by the items between the head
    and the previous dart. -/
theorem runOf_cons (f : D → D → List Item) (p w : D) (ws : List D) : runOf f p (w :: ws) = runOf f w ws ++ f w p :=
  rfl

/-- **A run split at a concatenation**: the later run first, read from the last dart of the earlier one. -/
theorem runOf_append (f : D → D → List Item) : ∀ (p : D) (L₁ L₂ : List D),
    runOf f p (L₁ ++ L₂) = runOf f (L₁.getLast?.getD p) L₂ ++ runOf f p L₁
  | p, [], L₂ => by simp [runOf]
  | p, w :: L₁, L₂ => by
      rw [List.cons_append, runOf_cons, runOf_append f w L₁ L₂, runOf_cons, List.getLast?_cons, Option.getD_some,
        List.append_assoc]

/-- **A run of units with cups inserted.** -/
theorem runOf_cupsIn {f f' : D → D → List Item} (cupsOf : D → D → List (List ℕ × List ℕ)) :
    ∀ (p : D) (L : List D), (∀ pr ∈ pairsOf p L, CupsIn (f pr.1 pr.2) (f' pr.1 pr.2) (cupsOf pr.1 pr.2)) →
      CupsIn (runOf f p L) (runOf f' p L) (chainCups cupsOf p L)
  | p, [], _ => CupsIn.nil
  | p, w :: ws, h => by
      simp only [runOf_cons, chainCups]
      exact (runOf_cupsIn cupsOf w ws fun pr hpr => h pr (by simp [pairsOf, hpr])).append
        (h (w, p) (by simp [pairsOf]))

end Runs

/-! ### The reading of a white face from the middle of a white corner -/

section Units

variable {D : Type} (dc : Deco D) (X C Y : D → List Item)

/-- **The unit of a dart** of a white face whose white corners are cut as `X ++ C ++ Y`: the middle and the end of the
white corner at the dart, the fringe interval along its edge, and the start of the white corner at the dart before it
in the walk. -/
def Deco.unit (w w' : D) : List Item :=
  C (dc.right w) ++ Y (dc.right w) ++ (dc.fringeLegs (dc.right w)).map Sum.inl ++ X (dc.right w')

variable {dc X C Y}

/-- **A run of entries is a run of units**, shifted by a part of a white corner at each end. -/
theorem Deco.chain_units (hseg : ∀ u, dc.seg u = X u ++ C u ++ Y u) : ∀ (p : D) (L : List D) (w : D),
    dc.chain p (L ++ [w]) = (dc.fringeLegs (dc.right w)).map Sum.inl ++ X (dc.right (L.getLast?.getD p)) ++
      runOf (dc.unit X C Y) p L ++ C (dc.right p) ++ Y (dc.right p)
  | p, [], w => by simp [Deco.chain, Deco.entry, hseg, runOf, List.append_assoc]
  | p, a :: L, w => by
      rw [List.cons_append, Deco.chain_cons, Deco.chain_units hseg a L w, runOf_cons, List.getLast?_cons,
        Option.getD_some]
      simp only [Deco.entry, hseg, Deco.unit, List.append_assoc]

/-- **The reading of a white face is a rotation of the run of its units**: listed with the last dart `g`, the reading is
`P ++ S` and the run of units from `g` is `S ++ P`, where `S` is the middle and the end of the white corner at `g`. -/
theorem Deco.reading_units (hseg : ∀ u, dc.seg u = X u ++ C u ++ Y u) (L : List D) (g : D) :
    dc.reading (L ++ [g]) = ((dc.fringeLegs (dc.right g)).map Sum.inl ++ X (dc.right (L.getLast?.getD g)) ++
        runOf (dc.unit X C Y) g L) ++ (C (dc.right g) ++ Y (dc.right g)) ∧
      runOf (dc.unit X C Y) g (L ++ [g]) = (C (dc.right g) ++ Y (dc.right g)) ++
        ((dc.fringeLegs (dc.right g)).map Sum.inl ++ X (dc.right (L.getLast?.getD g)) ++
          runOf (dc.unit X C Y) g L) := by
  constructor
  · have hg : (L ++ [g]).getLast? = some g := by simp
    unfold Deco.reading
    rw [hg]
    dsimp only
    rw [Deco.chain_units hseg]
    simp only [List.append_assoc]
  · rw [runOf_append, runOf_cons, runOf_nil, List.nil_append]
    simp only [Deco.unit, List.append_assoc]

end Units

end SymPlGH.Decision.Even.Open
