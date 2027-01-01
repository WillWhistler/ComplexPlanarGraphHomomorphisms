module

public import SymPlGH.Hardness.Sorted.CyclesExtractNumeric
public import PlanarHom.RadialPottsMachinePrimitives
public import PlanarHom.ListMutationMachines
public import PlanarHom.ListFilterMachines
public import PlanarHom.ListMapMachines
public import PlanarHom.ListUnaryLengthMachine
public import PlanarHom.SelectedStretchMachines

/-!
# The numeric query writer is polynomial time

See Lemma 27.12. Every part of `numericQuery` is a list built by
ranges, maps with a retained context, filters, appends and binary
arithmetic on edge numbers, so it is computed in polynomial time from the
chain length (in unary), the labelled constraint rows, the edge count (in
unary) and the variable rows (`fp_numericQuery`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.RadialPotts.Numeric
open SymPlGH.Statement

/-- The source bit encodings. -/
abbrev PBE := PlanarHom.Complexity.BitEncoding

/-- Binary naturals. -/
abbrev bNat : PBE ℕ := PlanarHom.Complexity.BitEncoding.nat

/-- Unary naturals. -/
abbrev bUnary : PBE ℕ := PlanarHom.Complexity.BitEncoding.unaryNat

/-- Numeric rows in the source list code. -/
abbrev rowE : PBE NumericRow := bNat.prod bNat.list

/-- Numeric codes in the source list code. -/
abbrev codeE : PBE NumericCode := bNat.prod (rowE.list.prod rowE.list)

variable {A : Type} {ea : PBE A}

/-- A polynomial-time map with unary output is polynomial time with binary output. -/
theorem fp_toNat {n : A → ℕ} (hn : FP ea bUnary n) : FP ea bNat n :=
  hn.comp UnaryNatConversionMachine.fp_conversion

/-- A constant natural number is polynomial-time computable. -/
theorem fp_natConst (c : ℕ) : FP ea bNat (fun _ => c) := fp_const _ _ c

/-- Two polynomial-time natural maps give a polynomial-time map to the list of their values. -/
theorem fp_list2 {x y : A → ℕ} (hx : FP ea bNat x) (hy : FP ea bNat y) :
    FP ea bNat.list (fun a => [x a, y a]) :=
  (hx.pair ((hy.pair (fp_const ea bNat.list [])).comp
    (ListMutationMachines.fp_cons bNat))).comp (ListMutationMachines.fp_cons bNat)

/-- Three polynomial-time natural maps give a polynomial-time map to the list of their values. -/
theorem fp_list3 {x y z : A → ℕ} (hx : FP ea bNat x) (hy : FP ea bNat y)
    (hz : FP ea bNat z) : FP ea bNat.list (fun a => [x a, y a, z a]) :=
  (hx.pair (fp_list2 hy hz)).comp (ListMutationMachines.fp_cons bNat)

/-- The concatenation of two polynomial-time list maps is polynomial-time computable. -/
theorem fp_appendL {α : Type} {e : PBE α} {f g : A → List α} (hf : FP ea e.list f)
    (hg : FP ea e.list g) : FP ea e.list (fun a => f a ++ g a) :=
  (hf.pair hg).comp (ListMutationMachines.fp_append e)

/-- Projections of a pair input. -/
theorem fp_fstOf {B : Type} {eb : PBE B} : FP (ea.prod eb) ea Prod.fst := fp_fst ea eb
/-- The second projection is polynomial-time computable. -/
theorem fp_sndOf {B : Type} {eb : PBE B} : FP (ea.prod eb) eb Prod.snd := fp_snd ea eb

/-! ### The parts of the writer -/

/-- The numeric ring rows are polynomial-time computable. -/
theorem fp_nRing (B : ℕ) {M : A → ℕ} {E : A → ℕ} (hM : FP ea bNat M)
    (hE : FP ea bUnary E) : FP ea rowE.list (fun a => nRing B (M a) (E a)) := by
  have hi : FP (ea.prod bUnary) bNat (fun p => p.2) := fp_toNat fp_sndOf
  have hm : FP (ea.prod bUnary) bNat (fun p => M p.1) := fp_fstOf.comp hM
  have hprod := fp_mul hi hm
  have hf : FP (ea.prod bUnary) rowE
      (fun p => (B, [p.2 * M p.1 + 2, p.2 * M p.1 + 1, p.2 * M p.1])) :=
    (fp_natConst B).pair (fp_list3 (fp_add hprod (fp_natConst 2)) (fp_add hprod (fp_natConst 1)) hprod)
  exact (fp_rangeMap hE _ hf).congr fun a => rfl

/-- Mapping a polynomial-time function with the input retained over a polynomial-time list is
    polynomial-time computable. -/
theorem fp_withContext {α β : Type} {e : PBE α} {e' : PBE β} {xs : A → List α}
    (hxs : FP ea e.list xs) (f : A × α → β) (hf : FP (ea.prod e) e' f) :
    FP ea e'.list (fun a => (xs a).map fun x => f (a, x)) :=
  ((fp_id ea).pair hxs).comp (ListContextMachines.fp_mapWithContext ea e e' f hf)

/-- The numeric constraint rows are polynomial-time computable. -/
theorem fp_nCon (B : ℕ) {M J : A → ℕ} {rows : A → List NumericRow} (hM : FP ea bNat M)
    (hJ : FP ea bNat J) (hrows : FP ea rowE.list rows) :
    FP ea rowE.list (fun a => nCon B (M a) (J a) (rows a)) := by
  have hlab : FP (ea.prod rowE) bNat (fun p => conLab B p.2.1) := by
    have h0 : FP (ea.prod rowE) PlanarHom.Complexity.BitEncoding.nat (fun p => p.2.1) :=
      fp_sndOf.comp fp_fstOf
    have heq : FP (ea.prod rowE) PlanarHom.Complexity.BitEncoding.bool
        (fun p => decide (p.2.1 = 0)) := fp_eq h0 (fp_natConst 0)
    exact (FP.ite (p := fun p => p.2.1 = 0) heq (fp_natConst (B + 2))
      (fp_natConst (B + 3))).congr fun p => rfl
  have hports : FP (ea.prod rowE) bNat.list
      (fun p => p.2.2.map fun e => e * M p.1 + (2 * J p.1 + 3)) := by
    have hm : FP ((ea.prod rowE).prod bNat) bNat (fun q => q.2 * M q.1.1 + (2 * J q.1.1 + 3)) :=
      fp_add (fp_mul fp_sndOf (fp_fstOf.comp (fp_fstOf.comp hM)))
        (fp_add (fp_mul (fp_natConst 2) (fp_fstOf.comp (fp_fstOf.comp hJ))) (fp_natConst 3))
    exact fp_withContext (fp_sndOf.comp fp_sndOf) _ hm
  exact (fp_withContext hrows _ (hlab.pair hports)).congr fun a => rfl

/-- The numeric seed rows are polynomial-time computable. -/
theorem fp_nSeed (B : ℕ) {M J E : A → ℕ} (hM : FP ea bNat M) (hJ : FP ea bUnary J)
    (hE : FP ea bUnary E) : FP ea rowE.list (fun a => nSeed B (M a) (J a) (E a)) := by
  have hinner : FP (ea.prod bUnary) rowE.list (fun p => (List.range (J p.1)).map fun i =>
      ((B + 1 : ℕ), [p.2 * M p.1 + (2 * i + 3), p.2 * M p.1 + (2 * i + 4)])) := by
    have hg : FP ((ea.prod bUnary).prod bUnary) rowE (fun q =>
        ((B + 1 : ℕ), [q.1.2 * M q.1.1 + (2 * q.2 + 3), q.1.2 * M q.1.1 + (2 * q.2 + 4)])) := by
      have he : FP ((ea.prod bUnary).prod bUnary) bNat (fun q => q.1.2 * M q.1.1) :=
        fp_mul (fp_toNat (fp_fstOf.comp fp_sndOf)) (fp_fstOf.comp (fp_fstOf.comp hM))
      have hi : FP ((ea.prod bUnary).prod bUnary) bNat (fun q => 2 * q.2) :=
        fp_mul (fp_natConst 2) (fp_toNat fp_sndOf)
      exact (fp_natConst (B + 1)).pair (fp_list2 (fp_add he (fp_add hi (fp_natConst 3)))
        (fp_add he (fp_add hi (fp_natConst 4))))
    exact fp_rangeMap (fp_fstOf.comp hJ) _ hg
  exact (fp_rangeFlatMap hE _ hinner).congr fun a => rfl

/-- The numeric isolated rows are polynomial-time computable. -/
theorem fp_nIso (B : ℕ) {L : A → List NumericRow} (hL : FP ea rowE.list L) :
    FP ea rowE.list (fun a => nIso B (L a)) := by
  have hp : FP rowE PlanarHom.Complexity.BitEncoding.bool (fun r : NumericRow => r.2.isEmpty) := by
    have hlen : FP rowE bNat (fun r : NumericRow => r.2.length) :=
      fp_sndOf.comp (ListCodecMachines.fp_length bNat)
    exact (fp_eq hlen (fp_natConst 0)).congr fun r => by
      cases r.2 <;> simp
  have hf := (hL.comp (ListFilterMachines.fp_filter rowE _ hp)).comp
    (ListMapMachines.fp_map rowE rowE (fun _ => ((B + 4 : ℕ), ([] : List ℕ))) (fp_const _ _ _))
  exact hf.congr fun a => rfl

/-- The numeric strand rows are polynomial-time computable. -/
theorem fp_nStrand {M : A → ℕ} {L : A → List NumericRow} (hM : FP ea bNat M)
    (hL : FP ea rowE.list L) : FP ea rowE.list (fun a => nStrand (M a) (L a)) := by
  have hrow : FP (ea.prod rowE) rowE.list (fun p => (List.range p.2.2.length).map fun i =>
      ((0 : ℕ), [p.2.2.getD i 0 * M p.1,
        p.2.2.getD ((i + p.2.2.length - 1) % p.2.2.length) 0 * M p.1 + 1])) := by
    have hn : FP (ea.prod rowE) bUnary (fun p => p.2.2.length) :=
      fp_sndOf.comp (fp_sndOf.comp (ListUnaryLengthMachine.fp_length bNat))
    have hg : FP ((ea.prod rowE).prod bUnary) rowE (fun q =>
        ((0 : ℕ), [q.1.2.2.getD q.2 0 * M q.1.1,
          q.1.2.2.getD ((q.2 + q.1.2.2.length - 1) % q.1.2.2.length) 0 * M q.1.1 + 1])) := by
      have hps : FP ((ea.prod rowE).prod bUnary) bNat.list (fun q => q.1.2.2) :=
        fp_fstOf.comp (fp_sndOf.comp fp_sndOf)
      have hlen : FP ((ea.prod rowE).prod bUnary) bNat (fun q => q.1.2.2.length) :=
        hps.comp (ListCodecMachines.fp_length bNat)
      have hi : FP ((ea.prod rowE).prod bUnary) bNat (fun q => q.2) := fp_toNat fp_sndOf
      have hm : FP ((ea.prod rowE).prod bUnary) bNat (fun q => M q.1.1) :=
        fp_fstOf.comp (fp_fstOf.comp hM)
      have hprev : FP ((ea.prod rowE).prod bUnary) bNat
          (fun q => (q.2 + q.1.2.2.length - 1) % q.1.2.2.length) :=
        fp_mod (fp_sub (fp_add hi hlen) (fp_natConst 1)) hlen
      exact (fp_natConst 0).pair (fp_list2 (fp_mul (fp_natGetD hps hi) hm)
        (fp_add (fp_mul (fp_natGetD hps hprev) hm) (fp_natConst 1)))
    exact fp_rangeMap hn _ hg
  have h := (fp_withContext hL _ hrow).comp (ListFlattenMachines.fp_flatten rowE)
  exact h.congr fun a => rfl

/-- The numeric chain rows are polynomial-time computable. -/
theorem fp_nChain {M J E : A → ℕ} (hM : FP ea bNat M) (hJ : FP ea bUnary J)
    (hE : FP ea bUnary E) : FP ea rowE.list (fun a => nChain (M a) (J a) (E a)) := by
  have hJ1 : FP ea bUnary (fun a => J a + 1) := hJ.comp UnaryArithmeticMachines.fp_succ
  have hinner : FP (ea.prod bUnary) rowE.list (fun p => (List.range (J p.1 + 1)).map fun t =>
      ((0 : ℕ), [p.2 * M p.1 + (2 * t + 2), p.2 * M p.1 + (2 * t + 3)])) := by
    have hg : FP ((ea.prod bUnary).prod bUnary) rowE (fun q =>
        ((0 : ℕ), [q.1.2 * M q.1.1 + (2 * q.2 + 2), q.1.2 * M q.1.1 + (2 * q.2 + 3)])) := by
      have he : FP ((ea.prod bUnary).prod bUnary) bNat (fun q => q.1.2 * M q.1.1) :=
        fp_mul (fp_toNat (fp_fstOf.comp fp_sndOf)) (fp_fstOf.comp (fp_fstOf.comp hM))
      have hi : FP ((ea.prod bUnary).prod bUnary) bNat (fun q => 2 * q.2) :=
        fp_mul (fp_natConst 2) (fp_toNat fp_sndOf)
      exact (fp_natConst 0).pair (fp_list2 (fp_add he (fp_add hi (fp_natConst 2)))
        (fp_add he (fp_add hi (fp_natConst 3))))
    exact fp_rangeMap (fp_fstOf.comp hJ1) _ hg
  exact (fp_rangeFlatMap hE _ hinner).congr fun a => rfl

/-- **The numeric query writer is polynomial time.** -/
theorem fp_numericQuery (B : ℕ) {J E : A → ℕ} {rows L : A → List NumericRow}
    (hJ : FP ea bUnary J) (hrows : FP ea rowE.list rows) (hE : FP ea bUnary E)
    (hL : FP ea rowE.list L) :
    FP ea codeE (fun a => numericQuery B (J a) (rows a) (E a) (L a)) := by
  have hJn := fp_toNat hJ
  have hM : FP ea bNat (fun a => 2 * J a + 4) := fp_add (fp_mul (fp_natConst 2) hJn) (fp_natConst 4)
  have hcount : FP ea bNat (fun a => E a * (2 * J a + 4)) := fp_mul (fp_toNat hE) hM
  have hleft := fp_appendL (fp_appendL (fp_appendL (fp_nRing B hM hE) (fp_nCon B hM hJn hrows))
    (fp_nSeed B hM hJ hE)) (fp_nIso B hL)
  have hright := fp_appendL (fp_nStrand hM hL) (fp_nChain hM hJ hE)
  exact (hcount.pair (hleft.pair hright)).congr fun a => rfl


end SymPlGH.Hardness.Sorted.Cycles.Extract
