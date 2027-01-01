module

public import SymPlGH.Problem.NativeFine.NativeFineExchangeShores
public import SymPlGH.Problem.Masked.MaskedFineSelfPassage
public import SymPlGH.Problem.Spectator.SpectatorWalshClassCharts

/-!
# Fine self-passages from the original support pair

A selected flat state supplies its neutral indicator and the
negative-charge field on that same support. The two shores use
the same endomorphism construction with exchanged colours.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.UnmarkedUnary
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Classical Matrix

namespace SelectedUnary

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

variable (U : SelectedUnary R true)

end SelectedUnary

open SymPlGH.TwoSorted.SelectedUnary

namespace PlacedFineClassProjection

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "emb" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun i j : Fin q => emb (P.block i j))
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "ls" => (fun _ : Fin 1 => false)
local notation "rr" => Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)

end PlacedFineClassProjection

namespace Spectator.PlacedTagOneSupportPair

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (pair : PlacedTagOneSupportPair R)

local notation "emb" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun i j : Fin q => emb (P.block i j))
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "ls" => (fun _ : Fin 1 => false)
local notation "rs" => (fun _ : Fin 1 => true)

end Spectator.PlacedTagOneSupportPair
end SymPlGH.TwoSorted
