module

public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerAssembly
public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerMachines

/-!
# Colour prefix sums from pinned one-face evaluation

The one-face criterion of Section 48. Under pinned one-face evaluation, the
prefix sums of the colour weights of a coordinate are computed in polynomial
time in the reading order that reads the components one after another, each
along the dual-tree schedule of its genus-zero rotation system
(`colourPrefixProgramOfPinned`).

A prefix fixes the colours of the first `k` vertices read and the leading bits
of the next one. Its sum is the integer sum of the colour weights agreeing with
these colours, or the sum of at most `q` such sums for the colours whose block
extends the leading bits (`condSum_eq_pinned`). Each such sum is `D₀ D^|E|`
times the coordinate `j` of the pinned sum of the input, which is the product
over the components of the weights of their deleted edges and the pinned
values of their stages; the hypothesis evaluates the stages with an edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines

/-- Bit encodings of the machine interface. -/
local notation "Bits" => PlanarHom.Complexity.BitEncoding

variable {q : ℕ} (P : Presentation q) (j : Fin P.field.dimension)

/-- Field values in the fixed basis. -/
local notation "KBits" => numberFieldEncoding P.field.planarHomBasis

/-! ### The integer pinned sums -/

/-- The scale `D₀ D^|E|` of a plane input. -/
def scaleFactor (G : PlaneGraphInput) : P.field.K :=
  algebraMap ℚ P.field.K ((unitScale P : ℚ) * (tableScale P : ℚ) ^ G.val.edges.length)

/-- The integer pinned sum computed from the components: zero when a pin
colour is not a colour, and otherwise the coordinate `j` of `D₀ D^|E|` times
the product of the values of the components at their stages. -/
def pinnedValueInt (G : PlaneGraphInput) (pins : List (ℕ × ℕ)) : ℤ :=
  if pins.all (fun p => decide (p.2 < q)) then
    (P.field.planarHomBasis.equivFun (scaleFactor P G * itemsValue P G pins) j).num
  else 0

variable {hR : StageRowsSpec} {hF : StageFaceSpec hR}

theorem pinnedValueInt_eq (hV : StageValueSpec hR hF) (hS : ScheduleReadSpec)
    (G : PlaneGraphInput) (pins : List (ℕ × ℕ)) (K0 : ℕ)
    (hpins : pins.map Prod.fst = (globalOrder (componentRecords G)).take K0) :
    pinnedValueInt P j G pins = pinnedWeightSum P j G pins := by
  classical
  unfold pinnedValueInt
  split_ifs with hall
  · have hcol : ∀ p ∈ pins, p.2 < q := by
      intro p hp
      have := List.all_eq_true.1 hall p hp
      simpa using this
    have hitems : itemsValue P G pins = pinnedGraphSum P G pins := by
      rw [pinnedGraphSum_eq_stages P hV hS G pins K0 hpins hcol]
      unfold itemsValue componentItems
      rw [sanitizePins_of_lt hcol, List.map_map]
      rfl
    rw [hitems, P.field.planarHomBasis_coordinates, scaleFactor, ← Algebra.smul_def, map_smul]
    have hc := cast_pinnedWeightSum P j G pins
    rw [Pi.smul_apply, smul_eq_mul, ← hc, Rat.num_intCast]
  · symm
    unfold pinnedWeightSum
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [ite_eq_right]
    intro hA
    apply hall
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨h, hv⟩ := hA p hp
    rw [← hv]
    simp

theorem fp_pinnedValueInt (D : SchedulePrograms) (hF : StageFaceSpec hR) (hS : ScheduleReadSpec)
    (h : PinnedOneFaceEvaluation P) :
    FP inPinsBits BitEncoding.int (fun z => pinnedValueInt P j z.1 z.2) := by
  have hpow := ((fp_fst publicInputBits pinsBits).comp fp_publicEdgeCount).comp
    (PlanarHom.FixedPowerMachines.fp_power P.field.planarHomBasis
      (algebraMap ℚ P.field.K (tableScale P : ℚ)))
  have hscale : FP inPinsBits KBits (fun z => scaleFactor P z.1) :=
    (((fp_const inPinsBits KBits (algebraMap ℚ P.field.K (unitScale P : ℚ))).pair hpow).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication _)).congr fun z => by
        simp [scaleFactor, map_mul, map_pow]
  have hv := (((hscale.pair (fp_itemsValue P D hF hS h)).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication _)).comp
      (PlanarHom.FixedFieldArithmetic.fp_coordinate _ j)).comp
        PlanarHom.ArithmeticCircuitPrimitives.fp_rat_num
  -- every pin colour is a colour
  let PB := BitEncoding.nat.prod BitEncoding.nat
  have hbad : FP PB BitEncoding.bool (fun p => !decide (p.2 < q)) :=
    ((PlanarHom.RadialPotts.Numeric.fp_lt (fp_snd _ _) (fp_const _ BitEncoding.nat q)).pair
      (fp_const _ BitEncoding.bool true)).comp
        (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun p => !p.1) |>.congr fun p => rfl
  have hany := (fp_snd publicInputBits pinsBits).comp
    (PlanarHom.ListPredicateMachines.fp_any PB _ hbad)
  have hall : FP inPinsBits BitEncoding.bool
      (fun z => decide (z.2.all (fun p => decide (p.2 < q)) = true)) :=
    ((hany.pair (fp_const _ BitEncoding.bool true)).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun p => !p.1)).congr fun z => by
        rw [Bool.eq_iff_iff]
        simp [List.all_eq_true]
  exact (FP.ite hall hv (fp_const _ _ 0)).congr fun z => by
    unfold pinnedValueInt
    simp only [Function.comp_apply]

/-! ### The prefix sum -/

/-- The prescribed colours of the full blocks of `u`, as the program reads them. -/
def prefixPinsProg (b : ℕ) (order : List ℕ) (u : List Bool) : List (ℕ × ℕ) :=
  ((List.range u.length).filter fun i => decide (i < u.length / b)).map fun i =>
    (order.getD i 0, tableValue b ((u.drop (b * i)).take b))

theorem filter_range_lt_eq (n r : ℕ) (h : r ≤ n) :
    (List.range n).filter (fun i => decide (i < r)) = List.range r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append,
    List.filter_eq_self.2 (fun i hi => by simpa using hi),
    List.filter_eq_nil_iff.2 (fun i hi => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hi
      simp), List.append_nil]

theorem prefixPinsProg_eq (b : ℕ) (order : List ℕ) (u : List Bool) :
    prefixPinsProg b order u = prefixPins b order u (u.length / b) := by
  unfold prefixPinsProg prefixPins
  rw [filter_range_lt_eq _ _ (Nat.div_le_self _ _)]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  congr 1
  apply tableValue_eq_blockValue
  rw [List.length_take, List.length_drop]
  have h1 : b * i + b ≤ b * (u.length / b) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have h2 := Nat.mul_div_le u.length b
  omega

/-- **The prefix sum as the program computes it.** -/
def prefixValue (G : PlaneGraphInput) (u : List Bool) : ℤ :=
  if u.drop (colourBits q * (u.length / colourBits q)) = [] then
    pinnedValueInt P j G (prefixPinsProg (colourBits q) (globalOrder (componentRecords G)) u)
  else ∑ c : Fin q,
    if u.drop (colourBits q * (u.length / colourBits q)) <+: colourCode (colourBits q) c then
      pinnedValueInt P j G (prefixPinsProg (colourBits q) (globalOrder (componentRecords G)) u ++
        [((globalOrder (componentRecords G)).getD (u.length / colourBits q) 0, c.val)])
    else 0

theorem map_fst_prefixPins (b : ℕ) (order : List ℕ) (u : List Bool) (k : ℕ)
    (hk : k ≤ order.length) :
    (prefixPins b order u k).map Prod.fst = order.take k := by
  unfold prefixPins
  rw [List.map_map]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_take]
    simp only [List.length_map, List.length_range] at h1
    rw [List.getD_eq_getElem _ _ (by omega)]

theorem take_append_getD (o : List ℕ) (k : ℕ) (hk : k < o.length) :
    o.take k ++ [o.getD k 0] = o.take (k + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]
  rfl

theorem prefixValue_eq (hV : StageValueSpec hR hF) (hS : ScheduleReadSpec)
    (G : PlaneGraphInput) (u : List Bool) (hu : u.length ≤ G.val.vertices * colourBits q) :
    prefixValue P j G u = condSum P j G (globalOrder (componentRecords G)) u := by
  have horder := isReadingOrder_globalOrder component_split hS G
  have hlen : (globalOrder (componentRecords G)).length = G.val.vertices := by
    rw [horder.length_eq, List.length_range]
  rw [condSum_eq_pinned P j G _ horder u hu]
  unfold prefixValue
  set b := colourBits q
  set k := u.length / b
  set o := globalOrder (componentRecords G)
  have hkn : k ≤ G.val.vertices := by
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · simp [k, h0]
    · exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hu)
  rw [prefixPinsProg_eq]
  split_ifs with hnil
  · exact pinnedValueInt_eq P j hV hS G _ k (map_fst_prefixPins b o u k (by omega))
  · have hkn' : k < G.val.vertices := by
      rcases Nat.lt_or_ge k G.val.vertices with h | h
      · exact h
      · exfalso; apply hnil
        apply List.eq_nil_of_length_eq_zero
        rw [List.length_drop]
        have : G.val.vertices * b ≤
            b * k := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · refine pinnedValueInt_eq P j hV hS G _ (k + 1) ?_
      rw [List.map_append, map_fst_prefixPins b o u k (by omega)]
      exact take_append_getD o k (by omega)
    · rfl

/-! ### Machines for the prefix sum -/

theorem fp_globalOrder (D : SchedulePrograms) :
    FP publicInputBits BitEncoding.nat.list (fun G => globalOrder (componentRecords G)) := by
  have hblock : FP componentRecordBits BitEncoding.nat.list
      (fun t => (readingOrder t.2).map fun i => t.1.getD i 0) := by
    have hro := (fp_snd BitEncoding.nat.list rawComponentBits).comp (fp_readingOrder D)
    have helem : FP (BitEncoding.nat.list.prod BitEncoding.nat) BitEncoding.nat
        (fun w => w.1.getD w.2 0) := PlanarHom.FisherCodeMachines.fp_getD BitEncoding.nat 0
    exact (((fp_fst _ _).pair hro).comp
      (PlanarHom.ListContextMachines.fp_mapWithContext _ _ _ _ helem)).congr fun t => rfl
  exact ((component_split.polytime.comp (PlanarHom.ListMapMachines.fp_map _ _ _ hblock)).comp
    (PlanarHom.ListFlattenMachines.fp_flatten _)).congr fun G => by
      simp [globalOrder, List.flatMap_def]

theorem fp_eq_lists : FP (BitEncoding.bool.list.prod BitEncoding.bool.list) BitEncoding.bool
    (fun w => decide (w.1 = w.2)) := by
  have hm := PlanarHom.ListMapMachines.fp_map BitEncoding.bool BitEncoding.nat Bool.toNat
      fp_boolToNat
  have hp := (((fp_fst _ _).comp hm).pair ((fp_snd _ _).comp hm)).comp
    PlanarHom.NatWordComparisonMachines.fp_equal
  refine hp.congr fun w => ?_
  simp only [Function.comp_apply]
  exact decide_eq_decide.2 ⟨fun h => map_toNat_injective h, fun h => by rw [h]⟩

/-- A plane input and a bit word, in the bits of the colour prefix programs. -/
abbrev prefixInputBits : Bits (PlaneGraphInput × List Bool) :=
  BitEncoding.ofLocal (SymPlGH.prodBitEncoding graphBits pathBits)

theorem fp_prefixValue (D : SchedulePrograms) (hF : StageFaceSpec hR) (hS : ScheduleReadSpec)
    (h : PinnedOneFaceEvaluation P) :
    FP prefixInputBits BitEncoding.int (fun z => prefixValue P j z.1 z.2) := by
  classical
  set b := colourBits q
  have hG : FP prefixInputBits publicInputBits Prod.fst :=
    FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectFirst graphBits pathBits) |>.congr
      fun z => rfl
  have hu : FP prefixInputBits BitEncoding.bool.list Prod.snd := by
    have h1 := FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectSecond graphBits pathBits)
    have h2 : FP (BitEncoding.ofLocal pathBits) BitEncoding.bool.list id :=
      FP.transportInput (ea := BitEncoding.ofLocal pathBits)
        (eb := BitEncoding.ofLocal (SymPlGH.listBitEncoding BitEncoding.bool.toFinEncoding)) id
            (fun a => by
          change (SymPlGH.listBitEncoding BitEncoding.bool.toFinEncoding).encode a =
            (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding).encode a
          simpa using SymPlGH.listBitEncoding_encode_map_of_encode_eq SymPlGH.boolBitEncoding
            BitEncoding.bool.toFinEncoding id (fun _ => rfl) a)
        (PlanarHom.SourceListRecode.fp_recode BitEncoding.bool)
    exact (h1.comp h2).congr fun z => rfl
  have ho := hG.comp (fp_globalOrder D)
  have hlen := hu.comp (PlanarHom.Complexity.ListCodecMachines.fp_length BitEncoding.bool)
  have hk : FP prefixInputBits BitEncoding.nat (fun z => z.2.length / b) :=
    PlanarHom.RadialPotts.Numeric.fp_div hlen (fp_const _ _ b)
  have hbk := PlanarHom.RadialPotts.Numeric.fp_mul (fp_const prefixInputBits BitEncoding.nat b) hk
  have hrest : FP prefixInputBits BitEncoding.bool.list
      (fun z => z.2.drop (b * (z.2.length / b))) :=
    (hbk.pair hu).comp (PlanarHom.ListDropMachines.fp_drop BitEncoding.bool false)
  -- the pins of the full blocks
  have hpins : FP prefixInputBits pinsBits
      (fun z => prefixPinsProg b (globalOrder (componentRecords z.1)) z.2) := by
    have hrange := (hu.comp (PlanarHom.ListUnaryLengthMachine.fp_length BitEncoding.bool)).comp
      PlanarHom.UnaryArithmeticMachines.fp_range
    have hlt : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.bool
        (fun w => decide (w.2 < w.1)) :=
      PlanarHom.RadialPotts.Numeric.fp_lt (fp_snd _ _) (fp_fst _ _)
    have hf := (hk.pair hrange).comp
      (PlanarHom.ListContextFilterMachines.fp_filterWithContext _ _ _ hlt)
    let C := BitEncoding.nat.list.prod BitEncoding.bool.list
    have hget : FP (C.prod BitEncoding.nat) BitEncoding.nat (fun w => w.1.1.getD w.2 0) :=
      (((fp_fst C BitEncoding.nat).comp (fp_fst _ _)).pair (fp_snd C BitEncoding.nat)).comp
        (PlanarHom.FisherCodeMachines.fp_getD BitEncoding.nat 0)
    have hdrop : FP (C.prod BitEncoding.nat) BitEncoding.bool.list
        (fun w => w.1.2.drop (b * w.2)) :=
      ((PlanarHom.RadialPotts.Numeric.fp_mul (fp_const _ BitEncoding.nat b)
          (fp_snd C BitEncoding.nat)).pair
        ((fp_fst C BitEncoding.nat).comp (fp_snd _ _))).comp
          (PlanarHom.ListDropMachines.fp_drop BitEncoding.bool false)
    have htake := ((hdrop.pair (fp_const _ BitEncoding.nat b)).comp
      (PlanarHom.ListPrefixMachines.fp_take BitEncoding.bool)).comp (fp_tableValue b)
    have helem := hget.pair htake
    have hm := ((ho.pair hu).pair hf).comp
      (PlanarHom.ListContextMachines.fp_mapWithContext C BitEncoding.nat _ _ helem)
    exact hm.congr fun z => rfl
  have hval := fp_pinnedValueInt P j D hF hS h
  have hbase := (hG.pair hpins).comp hval
  -- the sum over the colours of the next vertex
  have hterm : ∀ c ∈ (Finset.univ : Finset (Fin q)), FP prefixInputBits BitEncoding.int (fun z =>
      if z.2.drop (b * (z.2.length / b)) <+: colourCode b c then
        pinnedValueInt P j z.1 (prefixPinsProg b (globalOrder (componentRecords z.1)) z.2 ++
          [((globalOrder (componentRecords z.1)).getD (z.2.length / b) 0, c.val)])
      else 0) := by
    intro c _
    let PB := BitEncoding.nat.prod BitEncoding.nat
    have hv := (ho.pair hk).comp (PlanarHom.FisherCodeMachines.fp_getD BitEncoding.nat 0)
    have hpin : FP prefixInputBits PB (fun z => ((globalOrder (componentRecords z.1)).getD
        (z.2.length / b) 0, c.val)) := hv.pair (fp_const _ _ _)
    have hsingle := (hpin.pair (fp_const prefixInputBits PB.list [])).comp
      (PlanarHom.ListMutationMachines.fp_cons PB)
    have hext := (hpins.pair hsingle).comp (PlanarHom.ListMutationMachines.fp_append PB)
    have hextv := (hG.pair hext).comp hval
    have hcode := ((fp_const prefixInputBits BitEncoding.bool.list (colourCode b c)).pair
      (hrest.comp (PlanarHom.Complexity.ListCodecMachines.fp_length BitEncoding.bool))).comp
        (PlanarHom.ListPrefixMachines.fp_take BitEncoding.bool)
    have htest := (hrest.pair hcode).comp fp_eq_lists
    refine (FP.ite htest hextv (fp_const _ _ 0)).congr fun z => ?_
    simp only [Function.comp_apply]
    exact if_congr List.prefix_iff_eq_take.symm rfl rfl
  have hsum := fp_int_finset_sum prefixInputBits Finset.univ _ hterm
  have hempty : FP prefixInputBits BitEncoding.bool
      (fun z => decide (z.2.drop (b * (z.2.length / b)) = [])) :=
    (PlanarHom.RadialPotts.Numeric.fp_eq
      (hrest.comp (PlanarHom.Complexity.ListCodecMachines.fp_length BitEncoding.bool))
      (fp_const _ BitEncoding.nat 0)).congr fun z => by
        simp only [Function.comp_apply]
        exact decide_eq_decide.2 List.length_eq_zero_iff
  exact (FP.ite hempty hbase hsum).congr fun z => rfl

/-! ### The programs -/

/-- The reading order of a plane input as a structured program. -/
def globalOrderProgram (D : SchedulePrograms) :
    SymPlGH.Complexity.Structured.Program PlaneGraphInput (List ℕ) graphBits
      (SymPlGH.listBitEncoding SymPlGH.natBitEncoding) :=
  SymPlGH.Complexity.Structured.Program.ofPolytime _ _ (fun G => globalOrder (componentRecords G))
    ((fp_globalOrder D).comp (writesAs_list BitEncoding.nat))

/-- The prefix sum as a structured program. -/
def prefixValueProgram (D : SchedulePrograms) (hF : StageFaceSpec hR) (hS : ScheduleReadSpec)
    (h : PinnedOneFaceEvaluation P) :
    SymPlGH.Complexity.Structured.Program (PlaneGraphInput × List Bool) ℤ
      (SymPlGH.prodBitEncoding graphBits pathBits) SymPlGH.intBitEncoding :=
  SymPlGH.Complexity.Structured.Program.ofPolytime _ _ (fun z => prefixValue P j z.1 z.2)
    ((fp_prefixValue P j D hF hS h).comp writesAs_int)

/-- **Colour prefix sums from pinned one-face evaluation**, from the schedule:
given polynomial-time schedule programs whose stages satisfy the invariants of
the dual-tree schedule, pinned one-face evaluation gives polynomial-time prefix
sums of the colour weights of every coordinate in the reading order. -/
def colourPrefixProgramOfSchedule (D : SchedulePrograms) (hF : StageFaceSpec hR)
    (hV : StageValueSpec hR hF) (hS : ScheduleReadSpec) (h : PinnedOneFaceEvaluation P) :
    ColourPrefixProgram P j where
  order := globalOrderProgram D
  order_isReadingOrder G := isReadingOrder_globalOrder component_split hS G
  prefixSum := prefixValueProgram P j D hF hS h
  prefixSum_spec G u hu := prefixValue_eq P j hV hS G u hu

end SymPlGH.Paper.Witnesses
