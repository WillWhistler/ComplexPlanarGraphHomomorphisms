module

public import SymPlGH.Even.Direct.TD.TDFallbackTables
public import SymPlGH.Evaluation.Odd.Record.Even.EvenBaseTabsSOf
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvBase

/-!
# The tables of a base at a typed decorated program, with the fallbacks read off finite tables

Lemma 14.37, at the typed datum (Lemmas 14.24 and 14.37). At a typed decorated
program whose typed letters lie in a fixed alphabet, the base program with the fallbacks read off the fixed tables of
the read cups, the read caps and the transports (`cupTableProgram`, `capTableProgram`, `trTablePS`, at the weight `fbWTyped`) gives
a base with the tables of the program (`baseTabsS_typedTables`): the fallbacks are read in their tables
(`fbOKS_typedTables`) with entries of bounded weight (`ew_cupTableP_typed`, `ew_capTableP_typed`,
`ew_trTablePS_typed`), and the context and the slots of the base are those of the environment of every term at the
reading of the program (`envBase_tdEnv`), from the values of the decorations and the slots of the letter nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB lensOf)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {H : Type} [Group H] [Fintype H] (T₀ : LiftedLetters RT n H) (lo₀ : Letter → Fin n)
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
  (LB : LedgerOps Λ) (Gl : List ℕ) (Or Ir : ℕ → DecoSel RT RT.Perms) (K : ℕ) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ) (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters)) (Ks : ℕ)

/-- **The tables of the base of a typed decorated program, the fallbacks read off the fixed tables**: the base
program at the fixed tables of the read cups, the read caps and the transports over the alphabet gives a base with the
tables of the program (`BaseTabsS`). -/
def TypedBaseTabs (c₀ : CExpr RT.signature) (y₀ : List (Fin d)) (vals : List RT.Perms)
    (xs : List (DecoNode × Option (Slot RT × Slot RT))) (o i : OTab RT) : Prop :=
    BaseTabsS (datumExpansion lo' hd' table) lo cl tr tp tin tout (typedDecoProgram T₀ lo₀ tl P₀) D
      (letterCupOf lo' hd') (letterCapOf lo' hd') hF' Tb couponOut carries leaf
      (letterCupH lo' (decoAlg (typedDecoProgram T₀ lo₀ tl P₀) D) Tb leaf) lo cl tr tp tin tout Or Ir Gl K
      ((envBaseProgram Tb LB Gl code trProgram leafP LK
        (cupTableProgram (datumExpansion lo' hd' table) (letterCupOf lo' hd') Tb couponOut carries leaf
          (letterCupH lo' (SelAlg.explicit RT) Tb leaf) LB alpha)
        (capTableProgram (datumExpansion lo' hd' table) (letterCapOf lo' hd') hF' Tb couponOut carries leaf LB alpha) clP
        (trTablePS lo cl tr tp tin tout Tb couponOut carries leaf LB alpha Gl)
        (fbWTyped alpha lo' hd' hF' table lo cl tr tp tin tout Tb couponOut carries leaf LB Gl) Ks K).run
        (((c₀, typedDecoProgram T₀ lo₀ tl P₀), y₀), (vals, (xs, (o, i)))))

/-- **The base program at a typed decorated program, with the fallbacks read off the fixed tables, gives a base with
the tables of the program** (Lemma 14.37): when the typed letters lie in the alphabet, the transports of
the family are read by `trProgram` on a list of currents closed under them and holding the last current of every port word,
the currents by `clP`, the leaves by `leafP`, the values of the decorations by `vals`, the slots of the letter nodes
by `xs`, and the oracle values off the two tables. -/
theorem baseTabsS_typedTables (htl : ∀ x l, tl x l ∈ alpha)
    {leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry} (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (hKs : 1 ≤ Ks) (c₀ : CExpr RT.signature) (y₀ : List (Fin d)) (vals : List RT.Perms)
    (hvals : ∀ k, D.decoVal k = vals.getD k 1) (xs : List (DecoNode × Option (Slot RT × Slot RT)))
    (hxs1 : xs.map Prod.fst = typedDecoProgram T₀ lo₀ tl P₀) (hxs2 : ∀ x ∈ xs, x.2 = letterSlots D x.1)
    (o i : OTab RT) (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (htrP : ∀ x N, trProgram.run (x, N) = tr x N)
    (hlast : ∀ x, x < (typedDecoProgram T₀ lo₀ tl P₀).length →
      ∀ b, lastCur (pw (eraseDecorated (typedDecoProgram T₀ lo₀ tl P₀)) x b) ∈ Gl)
    (hcl : ∀ N ∈ Gl, clP.run N = cl N)
    (hor : ∀ off, otAt o off = (Or off).tokens) (hir : ∀ off, otAt i off = (Ir off).tokens) :

    TypedBaseTabs T₀ lo₀ tl P₀ alpha lo' hd' hF' table lo cl tr tp tin tout D Tb couponOut carries leaf LB Gl Or Ir K
      code trProgram leafP LK clP Ks c₀ y₀ vals xs o i := by
  have hE := envBase_tdEnv Tb LB Gl code trProgram leafP LK
    (cupTableProgram (datumExpansion lo' hd' table) (letterCupOf lo' hd') Tb couponOut carries leaf
      (letterCupH lo' (SelAlg.explicit RT) Tb leaf) LB alpha)
    (capTableProgram (datumExpansion lo' hd' table) (letterCapOf lo' hd') hF' Tb couponOut carries leaf LB alpha) clP
    (trTablePS lo cl tr tp tin tout Tb couponOut carries leaf LB alpha Gl)
    (fbWTyped alpha lo' hd' hF' table lo cl tr tp tin tout Tb couponOut carries leaf LB Gl) Ks K c₀
    (typedDecoProgram T₀ lo₀ tl P₀) y₀ vals xs o i D hvals hxs1 hxs2 hKs c₀ y₀
  refine baseTabsS_envBaseP_of (datumExpansion lo' hd' table) lo cl tr tp tin tout (typedDecoProgram T₀ lo₀ tl P₀) D
    (letterCupOf lo' hd') (letterCapOf lo' hd') hF' Tb couponOut carries leaf _ Or Ir Gl K LB code trProgram leafP LK _ _
    clP _ _ Ks hleafP hleafW hleafCol
    (ew_cupTableP_typed (alpha := alpha) (lo' := lo') (hd' := hd') (hF' := hF') (table := table) (lo := lo) (cl := cl)
      (tr := tr) (tp := tp) (tin := tin) (tout := tout) (Tb := Tb) (couponOut := couponOut) (carries := carries)
      (leaf := leaf) (LB := LB) (Gl := Gl))
    (ew_capTableP_typed (alpha := alpha) (lo' := lo') (hd' := hd') (hF' := hF') (table := table) (lo := lo) (cl := cl)
      (tr := tr) (tp := tp) (tin := tin) (tout := tout) (Tb := Tb) (couponOut := couponOut) (carries := carries)
      (leaf := leaf) (LB := LB) (Gl := Gl))
    (ew_trTablePS_typed (alpha := alpha) (lo' := lo') (hd' := hd') (hF' := hF') (table := table) (lo := lo) (cl := cl)
      (tr := tr) (tp := tp) (tin := tin) (tout := tout) (Tb := Tb) (couponOut := couponOut) (carries := carries)
      (leaf := leaf) (LB := LB) (Gl := Gl))
    hKs c₀ y₀ vals hvals hE.fits xs ?_ o i hG htrP hlast hcl
    (fbOKS_typedTables (T₀ := T₀) (lo₀ := lo₀) (tl := tl) (P₀ := P₀) (alpha := alpha) (lo' := lo') (hd' := hd')
      (hF' := hF') (table := table) (lo := lo) (cl := cl) (tr := tr) (tp := tp) (tin := tin) (tout := tout) (D := D)
      (Tb := Tb) (couponOut := couponOut) (carries := carries) (leaf := leaf) (LB := LB) (Gl := Gl) htl hlast)
    hor hir
  intro j
  have h := hE.slots j
  simpa only [tdEnv, envBaseProgram, Program.comp_run, projectSecond_run, envProgram_run] using h

end SymPlGH.Record.Direct
