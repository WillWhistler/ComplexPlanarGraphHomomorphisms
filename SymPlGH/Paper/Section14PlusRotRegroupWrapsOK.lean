module

public import SymPlGH.Paper.Section14PlusRotRegroupChains

/-!
# The conditions of the wraps and of the chains from those at the ports and the seams (Lemma 14.36, with Lemma 14.43)

The conditions on all ports and seams of the wraps (`WrapsOK`) follow from those at every port and every seam, where
there are at least as many seams as gaps between the ports (`wrapsOK_of_mem`). A chain has its seams (`ChainSeams`) where
every seam is present and there are enough of them (`chainSeams_of`), and the keys of its seams fit them
(`ChainSeamKeys`) where they fit every present seam (`chainSeamKeys_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {d : ℕ} {Dt : PTData P.R.signature d}

theorem rotSeamHeadD_mem {α : Type} {l : List α} (dflt : α) (h : l ≠ []) : l.headD dflt ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact List.mem_cons_self

/-- **The conditions of the wraps from those at the ports and the seams**, with at least as many seams as gaps. -/
theorem wrapsOK_of_mem (oR oL : Option (RotSide P)) (kaR kiR kaL kiL : ℕ → List PlusVarKey) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (Q : List (ℕ × Bool)) (m : ℕ),
      Q.length ≤ ss.length + 1 → (∀ q ∈ Q, RotPortOK Cat ws Dt oR oL q) →
      (∀ e ∈ ss, ∀ m', SeamOK Cat ws Dt oR oL kaR kiR kaL kiL e m') →
      WrapsOK Cat ws Dt oR oL kaR kiR kaL kiL ss Q m
  | _, [], _, _, _, _ => trivial
  | _, [q], _, _, hq, _ => hq q List.mem_cons_self
  | ss, q :: q' :: rest, m, hlen, hq, hs => by
      have hne : ss ≠ [] := by
        rintro rfl
        simp at hlen
      refine ⟨hq q List.mem_cons_self, hs _ (rotSeamHeadD_mem _ hne) m, ?_⟩
      refine wrapsOK_of_mem oR oL kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1) ?_
        (fun p hp => hq p (List.mem_cons_of_mem _ hp)) (fun e he => hs e (List.mem_of_mem_tail he))
      simp only [List.length_cons, List.length_tail] at hlen ⊢
      omega

/-- **A chain has its seams** where every seam is present and there are at least as many seams as gaps. -/
theorem chainSeams_of : ∀ (ss : List (Option (RotSide P))) (Q : List (ℕ × Bool)),
    Q.length ≤ ss.length + 1 → (∀ x ∈ ss, ∃ sm, x = some sm) → ChainSeams (P := P) ss Q
  | _, [], _, _ => trivial
  | _, [_], _, _ => trivial
  | ss, q :: q' :: rest, hlen, hall => by
      obtain ⟨x, ss', rfl⟩ : ∃ x ss', ss = x :: ss' := by
        cases ss with
        | nil => simp at hlen
        | cons x ss' => exact ⟨x, ss', rfl⟩
      obtain ⟨sm, rfl⟩ := hall x List.mem_cons_self
      refine ⟨⟨sm, rfl⟩, chainSeams_of ss' (q' :: rest) ?_ (fun y hy => hall y (List.mem_cons_of_mem _ hy))⟩
      simp only [List.length_cons] at hlen ⊢
      omega

/-- **The keys of the seams of a chain fit them** where they fit every present seam. -/
theorem chainSeamKeys_of (ka ki : ℕ → List PlusVarKey) : ∀ (ss : List (Option (RotSide P))) (Q : List (ℕ × Bool))
    (m : ℕ), (∀ x ∈ ss, ∀ sm, x = some sm → ∀ m', KOk P.X (Cat.plusProgram ws) sm.adj.expr (ka m') ∧
      KOk P.X (Cat.plusProgram ws) sm.incl.expr (ki m')) → ChainSeamKeys Cat ws ka ki ss Q m
  | _, [], _, _ => trivial
  | _, [_], _, _ => trivial
  | ss, q :: q' :: rest, m, hall => by
      refine ⟨fun sm hsm => ?_, chainSeamKeys_of ka ki ss.tail (q' :: rest) (m + 1)
        (fun y hy => hall y (List.mem_of_mem_tail hy))⟩
      cases ss with
      | nil => simp at hsm
      | cons x ss' =>
          simp only [List.head?_cons, Option.some.injEq] at hsm
          exact hall x List.mem_cons_self sm hsm m

end SymPlGH.Paper.Section14Composite
