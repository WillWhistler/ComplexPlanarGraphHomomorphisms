module

public import SymPlGH.Evaluation.Odd.Record.StateTransportCells
public import SymPlGH.Even.Direct.Route.RouteTDPrograms

/-!
# The fallbacks of the typed decorated program as finite tables

Lemma 14.37, at the typed datum (Lemma 14.24). At a node of a
decorated program read through its expansion the port word is the empty word or a letter of a letter node in one of its
orientations, so the read cups, the read caps and the transports through the expansion are read off fixed finite tables
over an alphabet holding the letters of the letter nodes (`fbOKS_tables`). The letters of the letter nodes of a typed
decorated program are typed letters (`typedDecoProgram_letter_mem`), and at the route the typed letters are the finitely
many typed letters of the canonical letters at the lifts (`routeTypedLetter_mem`). The read cup of a letter as one leaf
reads its selected word only through its expansion (`letterCupH_den`). So the fixed tables give the read cups, the read
caps and the transports through the expansion at the typed decorated program (`fbOKS_typedTables`), with entries of
bounded weight (`ew_cupTableP_typed`, `ew_capTableP_typed`, `ew_trTablePS_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (FbOKS fbOKS_tables cupTableProgram capTableProgram trTablePS cupFbVal capFbVal
  trFbValS cupKeys capKeys trKeys tableW ew_table_le ew)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The letters of a typed decorated program -/

section Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)

/-- The letter of a typed copy of a letter node is a typed letter. -/
theorem typedDecoNode_letter_mem {alpha : List Letter} (htl : ∀ x l, tl x l ∈ alpha) (P₀ : DecoProgram) (i : ℕ)
    (l : H) {p : Letter × (ℕ × ℕ)} (h : typedDecoNode T lo tl P₀ i l = .letter p) : p.1 ∈ alpha := by
  unfold typedDecoNode at h
  cases hn : P₀.node i with
  | letter q =>
      rw [hn] at h
      simp only [DecoNode.letter.injEq] at h
      rw [← h]
      exact htl _ _
  | empty => rw [hn] at h; simp at h
  | cat a b => rw [hn] at h; simp at h
  | dual a => rw [hn] at h; simp at h
  | deco a b => rw [hn] at h; simp at h

/-- **The letters of the letter nodes of a typed decorated program are typed letters** (Lemma 13.25): every letter
node is the typed copy of a letter node at a lift, so its letter lies in every list holding the typed letters. -/
theorem typedDecoProgram_letter_mem {alpha : List Letter} (htl : ∀ x l, tl x l ∈ alpha) (P₀ : DecoProgram) :
    ∀ j p, (typedDecoProgram T lo tl P₀).node j = .letter p → p.1 ∈ alpha := by
  intro j p hj
  unfold DecoProgram.node at hj
  by_cases hlt : j < (typedDecoProgram T lo tl P₀).length
  · rw [List.getD_eq_getElem _ _ hlt] at hj
    simp only [typedDecoProgram, List.getElem_ofFn] at hj
    split at hj
    · cases hj
    · exact typedDecoNode_letter_mem T lo tl htl P₀ _ _ hj
  · rw [List.getD_eq_default _ _ (not_lt.mp hlt)] at hj
    cases hj

end Letters

/-! ## The typed letters of the route -/

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}

/-- **The typed letters of the route are the entries of the table of the typed letters**: the typed letter of a letter
at a lift is the typed letter of its canonical letter, the letter of its datum letter, at the lift. -/
theorem routeTypedLetter_mem (C₀ : EvenDatumCore K' e names dimOf) (s : Letter → Equiv.Perm V) (x : Letter)
    (l : Equiv.Perm V) : routeTypedLetter names s x l ∈ (routeTypedLetterTable names s).flatten := by
  rw [List.mem_flatten]
  refine ⟨_, List.mem_map.mpr ⟨C₀.lo x, List.mem_finRange _, rfl⟩, ?_⟩
  refine List.mem_map.mpr ⟨(Fintype.equivFin (Equiv.Perm V) l : ℕ), List.mem_range.mpr (Fin.isLt _), ?_⟩
  rw [liftOfIdx_equivFin, untypedLetter_lo_canon C₀ x]
  rfl

end Route

/-! ## The fallback tables at the typed decorated program -/

section Tables

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- **The read cup of a letter as one leaf reads its selected word only through its expansion** (Section 14): read on
terms over a decorated program it is the read cup of the letter on the explicit selected word of the term. -/
theorem letterCupH_den (lo' : Letter → Fin RT.letters) (P : DecoProgram) (D : DecoReading RT)
    (Tb : EvenTables M hsize Λ val)
    (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e →
      RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry)
    (a : Letter) (h : RT.Perms) (σ : (decoAlg P D).Sel) (col : Fin M.blocks) :
    letterCupH lo' (decoAlg P D) Tb leaf a h σ col =
      letterCupH lo' (SelAlg.explicit RT) Tb leaf a h (DecoSel.den P D σ) col :=
  rfl

variable {n : ℕ} {H : Type} [Group H] [Fintype H] (T₀ : LiftedLetters RT n H) (lo₀ : Letter → Fin n)
  (tl : Letter → H → Letter) (P₀ : DecoProgram) (alpha : List Letter)
  (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a))
  (table : ℕ → (u v : Word) → Option (OExpr RT.signature (u.map lo') (v.map lo')))
  (lo : ℕ → Letter → Fin RT.letters) (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin RT.signature.coupons)
  (tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x])
  (D : DecoReading RT) (Tb : EvenTables M hsize Λ val)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e →
    RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry)
  (LB : EvenProg.LedgerOps Λ) (Gl : List ℕ)

/-- **The fixed tables give the fallbacks at the typed decorated program** (Lemma 14.37): over an alphabet
holding the typed letters, with the read cup of a letter read as one leaf, the table of the read cups, the table of the
read caps and the table of the transports read relative to the state give the read cup, the read cap and the two
transports through the expansion at every node of the typed program read through its expansion. At the expansion over
the datum its fields `cup` and `cap` are the fallbacks of the read cups and the read caps of the entry at the typed
datum. -/
theorem fbOKS_typedTables (htl : ∀ x l, tl x l ∈ alpha)
    (hlast : ∀ x, x < (typedDecoProgram T₀ lo₀ tl P₀).length →
      ∀ b, lastCur (pw (eraseDecorated (typedDecoProgram T₀ lo₀ tl P₀)) x b) ∈ Gl) :
    FbOKS (datumExpansion lo' hd' table) lo cl tr tp tin tout (typedDecoProgram T₀ lo₀ tl P₀) D (letterCupOf lo' hd')
      (letterCapOf lo' hd') hF' Tb couponOut carries leaf
      (letterCupH lo' (decoAlg (typedDecoProgram T₀ lo₀ tl P₀) D) Tb leaf) LB Gl
      (cupTableProgram (datumExpansion lo' hd' table) (letterCupOf lo' hd') Tb couponOut carries leaf
        (letterCupH lo' (SelAlg.explicit RT) Tb leaf) LB alpha)
      (capTableProgram (datumExpansion lo' hd' table) (letterCapOf lo' hd') hF' Tb couponOut carries leaf LB alpha)
      (trTablePS lo cl tr tp tin tout Tb couponOut carries leaf LB alpha Gl) :=
  fbOKS_tables lo cl tr tp tin tout Tb couponOut carries leaf LB alpha Gl (datumExpansion lo' hd' table)
    (typedDecoProgram T₀ lo₀ tl P₀) D (letterCupOf lo' hd') (letterCapOf lo' hd') hF'
    (letterCupH lo' (decoAlg (typedDecoProgram T₀ lo₀ tl P₀) D) Tb leaf) (letterCupH lo' (SelAlg.explicit RT) Tb leaf)
    (typedDecoProgram_letter_mem T₀ lo₀ tl htl P₀)
    (letterCupH_den lo' (typedDecoProgram T₀ lo₀ tl P₀) D Tb leaf) hlast

/-- **The weight of the fallback tables of the typed decorated program**: the sum of the weights of the entries of the
three tables. -/
def fbWTyped : ℕ :=
  tableW Tb LB (cupKeys alpha M.blocks)
      (cupFbVal (datumExpansion lo' hd' table) (letterCupOf lo' hd') Tb couponOut carries leaf
        (letterCupH lo' (SelAlg.explicit RT) Tb leaf)) +
    tableW Tb LB (capKeys alpha M.blocks)
      (capFbVal (datumExpansion lo' hd' table) (letterCapOf lo' hd') hF' Tb couponOut carries leaf) +
    tableW Tb LB (trKeys alpha Gl M.blocks) (trFbValS laws lo cl tr tp tin tout Tb couponOut carries leaf)

/-- The width of the cup fallback table is bounded. -/
theorem ew_cupTableP_typed (k : Word × RT.Perms × SelWord RT × Fin M.blocks) :
    ew Tb LB ((cupTableProgram (datumExpansion lo' hd' table) (letterCupOf lo' hd') Tb couponOut carries leaf
        (letterCupH lo' (SelAlg.explicit RT) Tb leaf) LB alpha).run k) ≤
      fbWTyped alpha lo' hd' hF' table lo cl tr tp tin tout Tb couponOut carries leaf LB Gl := by
  unfold cupTableProgram
  exact (ew_table_le Tb LB _ _ _ k).trans (Nat.le_add_right_of_le (Nat.le_add_right _ _))

/-- The width of the cap fallback table is bounded. -/
theorem ew_capTableP_typed (k : Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) :
    ew Tb LB ((capTableProgram (datumExpansion lo' hd' table) (letterCapOf lo' hd') hF' Tb couponOut carries leaf LB
        alpha).run k) ≤
      fbWTyped alpha lo' hd' hF' table lo cl tr tp tin tout Tb couponOut carries leaf LB Gl := by
  unfold capTableProgram
  exact (ew_table_le Tb LB _ _ _ k).trans (Nat.le_add_right_of_le (Nat.le_add_left _ _))

/-- The width of the transport fallback table is bounded. -/
theorem ew_trTablePS_typed (k : Word × ℕ × RT.Perms × SelWord RT × Fin M.blocks) :
    ew Tb LB ((trTablePS lo cl tr tp tin tout Tb couponOut carries leaf LB alpha Gl).run k) ≤
      fbWTyped alpha lo' hd' hF' table lo cl tr tp tin tout Tb couponOut carries leaf LB Gl := by
  unfold trTablePS
  exact (ew_table_le Tb LB _ _ _ k).trans (Nat.le_add_left _ _)

end Tables

end SymPlGH.Record.Direct
