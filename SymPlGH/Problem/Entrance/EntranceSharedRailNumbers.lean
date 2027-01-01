module

public import SymPlGH.Problem.Entrance.EntranceSeamIncidences
public import SymPlGH.Problem.Native.NativeRailTemplateExact
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.Natural

/-!
# Number the original fine rails and the added vacuum rails

The old numbers are unchanged on each shore. Each numbered original
midpoint reserves two further shared vertices on each shore. The same
pair of numbers serves its completed comparison and paid source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece

variable {E : Type} {width : E × Bool → ℕ} {left right n : ℕ}

def splitVacuumRails : (E × Bool × Fin 2) ≃ (E × Fin 2) ⊕ (E × Fin 2) where
  toFun
    | (e,false,i) => .inl (e,i)
    | (e,true,i) => .inr (e,i)
  invFun := Sum.elim (fun (e,i) => (e,false,i)) (fun (e,i) => (e,true,i))
  left_inv := by rintro ⟨e,(_|_),i⟩ <;> rfl
  right_inv := by rintro (⟨e,i⟩|⟨e,i⟩) <;> rfl

def vacuumRailNumber (edge : E ≃ Fin n) : E × Fin 2 ≃ Fin (n*2) :=
  (Equiv.prodCongr edge (Equiv.refl _)).trans finProdFinEquiv

/-- Append each native comparison's two bank ordinals to a given
shared old shore numbering. -/
def entranceSharedNumberWithBanks {Old : Type} (old : Old ≃ Fin left ⊕ Fin right) (edge : E ≃ Fin n) :
    (Old ⊕ (E × Bool × Fin 2)) ≃ Fin (left+n*2) ⊕ Fin (right+n*2) :=
  let bank := vacuumRailNumber edge
  ((Equiv.sumCongr old (splitVacuumRails.trans (Equiv.sumCongr bank bank))).trans
    (Equiv.sumSumSumComm _ _ _ _)).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- Old lanes retain the supplied shore-contiguous numbering;
new lanes are appended in the original midpoint order. -/
def entranceSharedRailNumber (old : EntranceFineLane width ≃ Fin left ⊕ Fin right) (edge : E ≃ Fin n) :
    EntranceSharedRail width ≃ Fin (left+n*2) ⊕ Fin (right+n*2) :=
  entranceSharedNumberWithBanks old edge

/-- The template socket of a rail: a fine rail or an added one. -/
def entranceSocketAddress {m n : ℕ} : Fin m ⊕ Fin n → TemplateSocket :=
  Sum.elim (fun i => (false,i.val)) (fun i => (true,i.val))

/-- An old rail keeps its actual address when bank rails are added. -/
theorem entranceSharedNumberWithBanks_old {Old : Type} (old : Old ≃ Fin left ⊕ Fin right)
    (edge : E ≃ Fin n) (lane : Old) :
    entranceSocketAddress (entranceSharedNumberWithBanks old edge (.inl lane)) = entranceSocketAddress (old lane) := by
  change entranceSocketAddress ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
    ((Equiv.sumSumSumComm (Fin left) (Fin right) (Fin (n*2)) (Fin (n*2))) (.inl (old lane)))) = _
  rcases old lane with i | i <;> rfl

/-- The appended bank address uses the printed native midpoint index. -/
theorem entranceSharedNumberWithBanks_vacuum {Old : Type} (old : Old ≃ Fin left ⊕ Fin right)
    (edge : E ≃ Fin n) (e : E) (bank : Bool) (i : Fin 2) :
    entranceSocketAddress (entranceSharedNumberWithBanks old edge (.inr (e,bank,i))) =
      (bank,(if bank then right else left) + (i.val+2*(edge e).val)) := by
  cases bank <;> rfl

abbrev N_entranceSharedRailNumbers := natBitEncoding
abbrev Row_entranceSharedRailNumbers := prodBitEncoding N_entranceSharedRailNumbers N_entranceSharedRailNumbers
abbrev EntranceSharedRailNumbers.Names := listBitEncoding templateSocketBits
open EntranceSharedRailNumbers

/-- Parse the old shore count and the printed original midpoint
number to compute one of its two shared bank sockets. -/
def entranceVacuumSocketProgram (bank : Bool) (i : Fin 2) :
    Program (ℕ × ℕ) TemplateSocket Row_entranceSharedRailNumbers templateSocketBits := by
  let base := projectFirst N_entranceSharedRailNumbers N_entranceSharedRailNumbers
  let index := projectSecond N_entranceSharedRailNumbers N_entranceSharedRailNumbers
  let twice := add.comp (index.fanout index)
  let offset := add.comp ((constant Row_entranceSharedRailNumbers N_entranceSharedRailNumbers i.val).fanout twice)
  exact (constant Row_entranceSharedRailNumbers boolBitEncoding bank).fanout (add.comp (base.fanout offset))

/-- Running `entranceVacuumSocketProgram` on `(base,e)` returns `(bank,base+(i.val+2*e))`. -/
@[simp] theorem entranceVacuumSocketProgram_run (bank : Bool) (i : Fin 2) (base e : ℕ) :
    (entranceVacuumSocketProgram bank i).run (base,e) = (bank,base+(i.val+2*e)) := by
  simp only [entranceVacuumSocketProgram,Program.comp_run,Program.fanout_run,constant_run,projectFirst_run,projectSecond_run,
    add_run,two_mul]

/-- Emit both physical addresses in un-reversed bank order. -/
def entranceVacuumSocketsProgram (bank : Bool) : Program (ℕ × ℕ) (List TemplateSocket) Row_entranceSharedRailNumbers Names :=
  (consFramedList templateSocketBits).comp ((entranceVacuumSocketProgram bank 0).fanout
    ((singletonFramedList templateSocketBits).comp (entranceVacuumSocketProgram bank 1)))

/-- The two vacuum sockets of edge `e` on a bank are `(bank, base + 2e)` and `(bank, base + 2e +
    1)`. -/
theorem entranceVacuumSocketsProgram_run (bank : Bool) (base e : ℕ) :
    (entranceVacuumSocketsProgram bank).run (base,e) = List.ofFn (fun i : Fin 2 => (bank,base+(i.val+2*e))) := by
  simp only [entranceVacuumSocketsProgram,Program.comp_run,Program.fanout_run,consFramedList_run,
    singletonFramedList_run,entranceVacuumSocketProgram_run]
  rfl

end SymPlGH.TwoSorted.NativeSourceOneRoster
