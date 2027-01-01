module

public import SymPlGH.Paper.Witnesses.RankOneParse

/-!
# Clashing pins

Two pins `(vertex, colour)` clash when they sit at one vertex with different colours. Whether
some two pins of a list clash is decided in polynomial time.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines

/-- Two pins at one vertex with different colours. -/
def pinClash (p : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  if p.1.1 = p.2.1 then !decide (p.1.2 = p.2.2) else false

/-- Some two pins prescribe different colours at one vertex. -/
def pinsClash (pins : List (ℕ × ℕ)) : Bool :=
  pins.any fun p => pins.any fun p' => pinClash (p, p')

theorem fp_pinClash : FP (pinPairBits.prod pinPairBits) BitEncoding.bool pinClash := by
  have heq1 : FP (pinPairBits.prod pinPairBits) BitEncoding.bool
      (fun p => decide (p.1.1 = p.2.1)) :=
    (((fp_fst _ _).comp (fp_fst _ _)).pair ((fp_snd _ _).comp (fp_fst _ _))).comp
      PlanarHom.NatListSumMachines.fp_equal
  have heq2 : FP (pinPairBits.prod pinPairBits) BitEncoding.bool
      (fun p => !decide (p.1.2 = p.2.2)) :=
    ((((fp_fst _ _).comp (fp_snd _ _)).pair ((fp_snd _ _).comp (fp_snd _ _))).comp
      PlanarHom.NatListSumMachines.fp_equal).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool not)
  exact (heq1.ite heq2 (fp_const _ _ false)).congr fun p => by unfold pinClash; rfl

theorem fp_pinsClash : FP pinPairBits.list BitEncoding.bool pinsClash := by
  have hinner := PlanarHom.ListPredicateMachines.fp_member pinPairBits pinClash fp_pinClash
  have hm := ((fp_id pinPairBits.list).pair (fp_id pinPairBits.list)).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext pinPairBits.list pinPairBits
      BitEncoding.bool (fun r => r.1.any fun p' => pinClash (r.2, p'))
      (((fp_snd _ _).pair (fp_fst _ _)).comp hinner))
  exact (hm.comp (PlanarHom.ListPredicateMachines.fp_any BitEncoding.bool id
    (fp_id BitEncoding.bool))).congr fun pins => by simp [pinsClash, List.any_map]

end SymPlGH.Paper.Witnesses
