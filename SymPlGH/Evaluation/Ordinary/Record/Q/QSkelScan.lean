module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QSysPrint

/-!
# The printed bit data from a list of layers

See Lemma 17.27. The printed bit data of a closed expression are computed from the list
of its layers, each given by its slot and the code of its atom, with three tables of the codes: the number of input
strands, the offsets of the output bits on the output strands and the number of output bits (`skelOfLayers`). One pass
keeps the counter of fresh variables and the variables on the strands of the current word, and records the port
variables of every layer. On the layers of a closed expression this is the printed bit data `qSkelOf`
(`skelOfLayers_layers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord.Strand

variable {Oc : Type} (inW : Oc → ℕ) (outOffs : Oc → List (List ℕ)) (outBits : Oc → ℕ)

/-- **One step of the pass over coded layers**: the counter, the variables on the strands and the recorded port
variables. -/
def scanStep (x : (ℕ × List (List ℕ)) × List (List ℕ)) (l : ℕ × Oc) : (ℕ × List (List ℕ)) × List (List ℕ) :=
  ((x.1.1 + outBits l.2,
    x.1.2.take l.1 ++ (outOffs l.2).map (List.map (x.1.1 + ·)) ++ x.1.2.drop (l.1 + inW l.2)),
    x.2 ++ [((outOffs l.2).map (List.map (x.1.1 + ·))).flatten ++ ((x.1.2.drop l.1).take (inW l.2)).flatten])

/-- **The printed bit data from coded layers**: the counter after the pass, and the codes with the recorded port
variables. -/
def skelOfLayers (Ls : List (ℕ × Oc)) : QSkel Oc :=
  ((Ls.foldl (scanStep inW outOffs outBits) ((1, []), [])).1.1,
    (Ls.map Prod.snd).zip (Ls.foldl (scanStep inW outOffs outBits) ((1, []), [])).2)

variable {n : ℕ} (nb : Fin n → ℕ) {A : Type} {inp out : A → List (Fin n)} (s : Fin n → ℕ)

/-- The per-strand lists after mapping the variables. -/
theorem perStrand_map (g : ℕ → ℕ) : ∀ (u : List (Fin n)) (f : WordBit nb u → ℕ),
    perStrand nb s u (fun b => g (f b)) = (perStrand nb s u f).map (List.map g)
  | [], _ => rfl
  | x :: w, f => by
    simp only [perStrand, perStrand_map g w, List.map_append, List.map_cons, List.map_map, List.map_replicate,
      List.map_nil]
    rfl

/-- The tables of the codes agree with the atoms: the number of input strands, the offsets of the output bits on the
output strands and the number of output bits. -/
structure CodeTablesAgree (ocOf : A → Oc) : Prop where
  inW : ∀ a, inW (ocOf a) = strandLen s (inp a)
  outOffs : ∀ a, outOffs (ocOf a) = perStrand nb s (out a) (bitIdx nb (out a))
  outBits : ∀ a, outBits (ocOf a) = wordBits nb (out a)

/-- Scanning the layers prints the skeleton of the expression. -/
theorem foldl_scanStep {ocOf : A → Oc} (H : CodeTablesAgree inW outOffs outBits nb (inp := inp) (out := out) s ocOf) :
    ∀ (L : List (ℕ × ℕ × A)) (c : ℕ) (st acc : List (List ℕ)),
      (L.map fun l => (l.1, ocOf l.2.2)).foldl (scanStep inW outOffs outBits) ((c, st), acc) =
        (((layerScan nb s (inp := inp) (out := out) L c st).2.1,
          (layerScan nb s (inp := inp) (out := out) L c st).2.2),
          acc ++ (layerScan nb s (inp := inp) (out := out) L c st).1)
  | [], _, _, _ => by simp [layerScan]
  | l :: L, c, st, acc => by
    have houts : (outOffs (ocOf l.2.2)).map (List.map (c + ·)) =
        perStrand nb s (out l.2.2) (fun b => c + bitIdx nb (out l.2.2) b) := by
      rw [H.outOffs, perStrand_map]
    simp only [List.map_cons, List.foldl_cons, scanStep, houts, H.inW, H.outBits]
    rw [foldl_scanStep H L]
    simp [layerScan, List.append_assoc]

/-- **The pass over the coded layers of a closed expression prints its bit data.** -/
theorem skelOfLayers_layers (hs : ∀ x, 0 < s x) {ocOf : A → Oc}
    (H : CodeTablesAgree inW outOffs outBits nb (inp := inp) (out := out) s ocOf)
    (e : PExpr A inp out [] []) :
    skelOfLayers inW outOffs outBits ((PExpr.layers s e).map fun l => (l.1, ocOf l.2.2)) = qSkelOf nb ocOf e := by
  have hscan := layerScan_layers nb s hs e 1 (noIds nb) []
  simp only [perStrand, List.append_nil] at hscan
  rw [skelOfLayers, foldl_scanStep inW outOffs outBits nb s H, hscan]
  refine Prod.ext rfl ?_
  rw [← zip_layers_emitE nb s ocOf e]
  simp [List.map_map, Function.comp_def]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
