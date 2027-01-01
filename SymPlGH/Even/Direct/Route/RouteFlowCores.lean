module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL
public import SymPlGH.Even.Direct.Route.RouteCutIslands
public import SymPlGH.Even.Direct.Route.RouteIslandLeafWords

/-!
# The condition along the outputs of the island cores at the nodes of the cores

Lemma 14.37 (the island cores are read by their outputs, node by node), Lemma 14.24.

The condition `C'` of the walk at the lifts is asked only along the outputs of the island cores (`FlowOutL`), at
nodes of the cores. So a stronger condition holds wherever `C'` holds, as soon as it follows from `C'` at the nodes of
the cores (`flowOutL_mono_occ`, `flowIL_mono_cores`): facts true of every node of an island core, such as the labels of
its tables, join the condition for free.

The tables of an island core are its closure coupon and the local, strip and leaf coupons of its enlarged root
(`islandCoreC_table`, from `tablesAll_enlargedC`), the decoders of its enlarged leaves holding no table. With the words
of the leaves this is the condition `CoreTab` at the nodes of an island core.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Mono

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool) (lift : Fin n → H)

end Mono

section Tables

variable {n : ℕ} {S : CouponSignature n}

/-- **A property of the tables of an expression holds at every table occurring in it.** -/
theorem tablesAll_of_cOccurs {P : ℕ → ℕ × Bool → ℕ × Bool → Prop} {l : ℕ} {a b : ℕ × Bool} :
    ∀ {c : CExpr S}, COccurs (.table l a b) c → c.TablesAll P → P l a b := by
  intro c h
  induction h with
  | refl => exact id
  | compL _ ih => exact fun hc => ih hc.1
  | compR _ ih => exact fun hc => ih hc.2
  | tens_l _ ih => exact fun hc => ih hc.1
  | tens_r _ ih => exact fun hc => ih hc.2

variable {closeL localL stripL leafL : ℕ → Bool}

/-- **The tables of an enlarged root are local, strip and leaf coupons**: the decoders of its enlarged leaves hold no
table. -/
theorem tablesAll_enlargedC {U : CExpr S} (h : EnlargedC localL stripL leafL U) :
    U.TablesAll (fun l _ _ => (localL l || stripL l || leafL l) = true) := by
  induction h with
  | node hl _ ih => exact ⟨show (_ || _ || _) = true by simp [hl], ih⟩
  | tensor _ _ ihf ihg => exact ⟨ihf, ihg⟩
  | strip hl _ ih => exact ⟨show (_ || _ || _) = true by simp [hl], trivial, ih, trivial⟩
  | leaf hl => simp [CExpr.TablesAll, hl]
  | decLeaf hl => simp [CExpr.TablesAll, decoderExpr, hl]

/-- **A table of an island core is a closure, local, strip or leaf coupon.** -/
theorem islandCoreC_table {J : CExpr S} (hJ : IslandCoreC closeL localL stripL leafL J) {l : ℕ} {a b : ℕ × Bool}
    (h : COccurs (.table l a b) J) : (closeL l || localL l || stripL l || leafL l) = true := by
  match J, hJ, h with
  | .comp (.table l₀ _ _) U, hJ, h =>
      rcases h.comp_inv with he | h | h
      · cases he
      · rcases h with _ | _
        simp [hJ.1]
      · have := tablesAll_of_cOccurs h (tablesAll_enlargedC hJ.2)
        simp only [Bool.or_eq_true] at this ⊢
        tauto

/-- **The condition of the tables of the island cores** (Lemma 14.37): a table is no transport, and it is a closure,
local or strip coupon, or a leaf coupon whose output word is among the words of the leaves. -/
def CoreTab (closeL localL stripL leafL : ℕ → Bool) (Zs : List Word) (ws : WordProgram) (trLabel : ℕ) :
    CExpr S → Prop
  | .table l _ b => l ≠ trLabel ∧
      ((closeL l || localL l || stripL l) = true ∨ (leafL l = true ∧ portWordAt ws b ∈ Zs))
  | _ => True

end Tables

end SymPlGH.Record.Direct
