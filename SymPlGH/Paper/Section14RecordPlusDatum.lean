module

public import SymPlGH.Even.Direct.LabelledRouteDataAt
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessDataOf
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryFields
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.Route.RouteDatumRange
public import SymPlGH.Even.Direct.Compile.CompileWordCaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The datum of the expansion of the closed diagram

The expansion `D⁺` of the closed diagram (Section 14.10, 'The expansion of the closed diagram') is made of local
tensors fixed with `W`, bends and crossings. Its strings are words of the letters of the table of the route (the wire
types of the kit spelled out), and its local tensors are coupons of one datum: the datum of the route (Section 14.10,
'The table') with the coupons it lacks.

* `PlusKey`: the added coupons. The crossing of the colour wire of a side (or of its dual) with a single letter, from
  the left or from the right, by the passage of the colour or by the inverse passage (`cross`); the equality tensor of
  a colour with two legs (`eq2`); the adjoint of a coupon of the route (`adj`; for the inclusion of a displacement wire
  into the matrices of a colour wire, the adjoint of the inclusion; for a transport, the inverse transport); and a
  fixed state of the table bent along a
  part of its legs, or the adjoint of such a map (`bend`; for the products of two base vectors, the maps `R` and
  `R*`, and for the listed readouts the readout from the colour wire).
* `EvenDatumCore'.withKeys`: a datum with further coupons, the same frame, names and readers.
* `plusCore X R ex`: the datum of the route at the typing `R` with the added coupons; `plusCore_rangeSection`: its
  entries lie in the field of the letters.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

/-! ## The added coupons -/

deriving instance DecidableEq for SymPlGH.NativeOwner.WordNode
deriving instance DecidableEq for SymPlGH.Record.Direct.Expr

/-- **The added coupons of the expansion.** `cross s c dir inv y`: the crossing of the colour wire `A_s` (its dual for
`c = true`) with the letter `y`, the colour entering from the left (`dir = false`) or from the right, by the passage of
the colour or by the inverse passage (`inv = true`); `eq2 a`: the equality tensor of a colour letter with two legs;
`adj k`: the adjoint of the coupon of the key `k` of the route catalogue; `bend l w n left adj`: the fixed state `l` on
`w` with its first `n` legs (`left = true`) or its legs from the `n`-th on bent to the input, or the adjoint of that
map; `tab l u v adj`: the fixed tensor `l` of the table from `u` to `v` (the closure of a chart), or its adjoint;
`mate l u v u' v' adj`: a reserved position from `u'` to `v'` named by the fixed tensor `l` from `u` to `v` (the words
of the dual letters), or from `v'` to `u'`, with the zero table; `recipe e ws`: the owner recipe `e` over the word
program `ws` (a fixed box of the entrance), from its input word to its output word; `eqCap a`: the equality tensor of
the letter `a` with two legs, on `a^∨ a`; `retype l u v u' v' adj`: a reserved position from `u'` to `v'` named by the
fixed tensor `l` from `u` to `v` (the undualled current), or from `v'` to `u'`, with the zero table; `flip l w n`: the fixed state `l` on `w`, its legs from the `n`-th on read as the input and its first `n`
legs as the output (a listed readout from the colour wire to the string of its wire type), with its entries. -/
inductive PlusKey
  | cross (s c dir inv : Bool) (y : Letter)
  | eq2 (a : Letter)
  | adj (k : CouponKey)
  | bend (l : ℕ) (w : Word) (n : ℕ) (left adj : Bool)
  | tab (l : ℕ) (u v : Word) (adj : Bool)
  | mate (l : ℕ) (u v u' v' : Word) (adj : Bool)
  | recipe (e : Expr) (ws : WordProgram)
  | eqCap (a : Letter)
  | retype (l : ℕ) (u v u' v' : Word) (adj : Bool)
  | flip (l : ℕ) (w : Word) (n : ℕ)
  deriving DecidableEq

section Keys

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (κ : RouteKeyData (K := K)) (ex : List PlusKey)

/-- The colour letter of a side, or its dual. -/
def colourLetter (s c : Bool) : Letter := (T.L.strand s, c)

/-- **The words of an added coupon.** -/
def plusWords : PlusKey → Word × Word
  | .cross s c dir _ y => if dir then ([y, colourLetter T s c], [colourLetter T s c, y])
      else ([colourLetter T s c, y], [y, colourLetter T s c])
  | .eq2 a => ([a], [a])
  | .adj k => ((κ.words (T := T) k).2, (κ.words (T := T) k).1)
  | .bend _ w n left adj =>
      let p := if left then (WordNode.dualWord (w.take n), w.drop n) else (WordNode.dualWord (w.drop n), w.take n)
      if adj then (p.2, p.1) else p
  | .tab _ u v adj => if adj then (v, u) else (u, v)
  | .mate _ _ _ u' v' adj => if adj then (v', u') else (u', v')
  | .recipe e ws => (e.src ws, e.tgt ws)
  | .eqCap a => ([(a.1, !a.2), a], [])
  | .retype _ _ _ u' v' adj => if adj then (v', u') else (u', v')
  | .flip _ w n => (w.drop n, w.take n)

/-- The passage of the colour of the side `s` through the letter `y`, at the colours `j'` (out), `j` (in) and the
coordinates `a'` (out), `a` (in) of the letter: the strand block `h^y_(j' j)(a', a)`. -/
def plusPassEntry (s : Bool) (y : Letter) (j' j a' a : ℕ) : K := T.pass s y j' j a' a

/-- **The entries of the crossings** at the output and input index lists. The passage `A y → y A` of the colour from
the left; its rotations by the genuine cups and caps give the dual colour from the right (a quarter turn), the dual
colour from the left over the dual letter (a half turn) and the colour from the right over the dual letter (three
quarters); the inverse passage `y A → A y` is the adjoint of the passage, with the same rotations. -/
def crossEntry (s c dir inv : Bool) (y : Letter) (o i : List ℕ) : K :=
  let o0 := o.headD 0
  let o1 := o.getD 1 0
  let i0 := i.headD 0
  let i1 := i.getD 1 0
  match c, dir, inv with
  | false, false, false => plusPassEntry T s y o1 i0 o0 i1
  | true, true, false => plusPassEntry T s y i1 o0 o1 i0
  | true, false, false => plusPassEntry T s (dualLetter y) i0 o1 i1 o0
  | false, true, false => plusPassEntry T s (dualLetter y) o0 i1 i0 o1
  | false, true, true => star (plusPassEntry T s y i1 o0 i0 o1)
  | false, false, true => star (plusPassEntry T s (dualLetter y) i0 o1 o0 i1)
  | true, true, true => star (plusPassEntry T s (dualLetter y) o0 i1 o1 i0)
  | true, false, true => star (plusPassEntry T s y o1 i0 i1 o0)

/-- **The entries of an added coupon**: the crossings; the identity on equal legs; the conjugate transpose of a fixed
tensor; a fixed state bent along the genuine caps (the input index list read reversed), or the adjoint of that map;
a fixed state read with its last legs as the input. The keys `mate` and `retype` are reserved positions of the
catalogue with the zero table. -/
def plusTable : PlusKey → List ℕ → List ℕ → K
  | .cross s c dir inv y => crossEntry T s c dir inv y
  | .eq2 _ => fun o i => if o = i then 1 else 0
  | .adj k => fun o i => star (κ.table (T := T) k i o)
  | .bend l w _ left adj =>
      let m : List ℕ → List ℕ → K := fun o i =>
        T.alphabet.coupon l [] w (if left then i.reverse ++ o else o ++ i.reverse) []
      if adj then fun o i => star (m i o) else m
  | .tab l u v adj => if adj then fun o i => star (T.alphabet.coupon l u v i o) else T.alphabet.coupon l u v
  | .mate _ _ _ _ _ _ => fun _ _ => 0
  | .recipe e ws => Expr.eval T.alphabet ws e
  | .eqCap _ => fun o i => if o = [] ∧ i.headD 0 = i.getD 1 0 then 1 else 0
  | .retype _ _ _ _ _ _ => fun _ _ => 0
  | .flip l w _ => fun o i => T.alphabet.coupon l [] w (o ++ i) []

/-- **The added coupons at the key data of the route**: the crossings with the letters of the names, the equality of the
rail letters with two legs, the adjoints of the coupons of the route, and every occurrence on the empty input bent at
every
split of its output, with the adjoints of the bent maps, and the further keys `ex`. -/
def plusKeys (ex : List PlusKey) : List PlusKey :=
  ([false, true].flatMap fun s => [false, true].flatMap fun c => [false, true].flatMap fun dir =>
      [false, true].flatMap fun inv => (nameLetters κ.names).map fun y => PlusKey.cross s c dir inv y) ++
    κ.railLetters.map PlusKey.eq2 ++
    (κ.keys (T := T)).map PlusKey.adj ++
    ((κ.occKeys (T := T)).flatMap fun k => match k with
      | .occ l [] w => (List.range (w.length + 1)).flatMap fun n =>
          [false, true].flatMap fun left => [false, true].map fun adj => PlusKey.bend l w n left adj
      | _ => []) ++
    ex

theorem cross_mem_plusKeys (s c dir inv : Bool) {y : Letter} (hy : y.1 ∈ κ.names) :
    PlusKey.cross s c dir inv y ∈ plusKeys T κ ex := by
  unfold plusKeys
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  have hy' := mem_nameLetters.mpr hy
  cases s <;> cases c <;> cases dir <;> cases inv <;> simp [hy']

theorem eq2_mem_plusKeys {a : Letter} (ha : a ∈ κ.railLetters) :
    PlusKey.eq2 a ∈ plusKeys T κ ex := by
  unfold plusKeys
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨a, ha, rfl⟩))))

theorem adj_mem_plusKeys {k : CouponKey} (h : k ∈ κ.keys (T := T)) : PlusKey.adj k ∈ plusKeys T κ ex := by
  unfold plusKeys
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, h, rfl⟩)))

theorem bend_mem_plusKeys {l : ℕ} {w : Word}
    (h : CouponKey.occ l [] w ∈ κ.occKeys (T := T)) {n : ℕ} (hn : n ≤ w.length) (left adj : Bool) :
    PlusKey.bend l w n left adj ∈ plusKeys T κ ex := by
  unfold plusKeys
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, h, ?_⟩))
  simp only
  refine List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), ?_⟩
  cases left <;> cases adj <;> simp

theorem extra_mem_plusKeys {k : PlusKey} (h : k ∈ ex) : k ∈ plusKeys T κ ex := by
  unfold plusKeys
  exact List.mem_append_right _ h

end Keys

/-! ## A datum with further coupons -/

namespace EvenDatumCore'

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}

/-- **The datum with further coupons**: the frame, the names and their carriers and readers of `C`, the coupons of `C`
followed by those of the keys `ks`, with their words and entries. -/
def withKeys (C : EvenDatumCore K' e names dimOf) (ks : List PlusKey) (words : PlusKey → Word × Word)
    (table : PlusKey → List ℕ → List ℕ → K') : EvenDatumCore K' e names dimOf :=
  { C with
    coupons := C.coupons + ks.length
    couponWords := fun k => if h : k.val < C.coupons then C.couponWords ⟨k.val, h⟩
      else words (ks[k.val - C.coupons]'(by have := k.2; omega))
    couponTable := fun k => if h : k.val < C.coupons then C.couponTable ⟨k.val, h⟩
      else table (ks[k.val - C.coupons]'(by have := k.2; omega)) }

variable (C : EvenDatumCore K' e names dimOf) (ks : List PlusKey) (words : PlusKey → Word × Word)
  (table : PlusKey → List ℕ → List ℕ → K')

/-- The coupon of an old coupon in the datum with further coupons. -/
def oldIdx (k : Fin C.coupons) : Fin (withKeys C ks words table).coupons :=
  ⟨k.val, by show k.val < C.coupons + ks.length; omega⟩

/-- **The coupon of a further key.** -/
def keyIdx (key : PlusKey) (h : key ∈ ks) : Fin (withKeys C ks words table).coupons :=
  ⟨C.coupons + ks.idxOf key, by show _ < C.coupons + ks.length; have := List.idxOf_lt_length_iff.mpr h; omega⟩

theorem getElem_eq_of_idxOf {n : ℕ} {key : PlusKey} (hn : n = ks.idxOf key) (hl : n < ks.length) :
    ks[n]'hl = key := by
  subst hn
  exact List.getElem_idxOf hl

theorem oldIdx_words (k : Fin C.coupons) :
    (withKeys C ks words table).couponWords (oldIdx C ks words table k) = C.couponWords k := by
  show (if h : k.val < C.coupons then C.couponWords ⟨k.val, h⟩ else _) = _
  simp only [k.2, ↓reduceDIte]

theorem oldIdx_table (k : Fin C.coupons) :
    (withKeys C ks words table).couponTable (oldIdx C ks words table k) = C.couponTable k := by
  show (if h : k.val < C.coupons then C.couponTable ⟨k.val, h⟩ else _) = _
  simp only [k.2, ↓reduceDIte]

theorem keyIdx_words (key : PlusKey) (h : key ∈ ks) :
    (withKeys C ks words table).couponWords (keyIdx C ks words table key h) = words key := by
  show (if h' : C.coupons + ks.idxOf key < C.coupons then C.couponWords ⟨_, h'⟩ else
    words (ks[C.coupons + ks.idxOf key - C.coupons]'(by have := List.idxOf_lt_length_iff.mpr h; omega))) = _
  simp only [Nat.not_lt.mpr (Nat.le_add_right C.coupons (ks.idxOf key)), ↓reduceDIte]
  rw [getElem_eq_of_idxOf ks (key := key) (by omega)]

theorem keyIdx_table (key : PlusKey) (h : key ∈ ks) :
    (withKeys C ks words table).couponTable (keyIdx C ks words table key h) = table key := by
  show (if h' : C.coupons + ks.idxOf key < C.coupons then C.couponTable ⟨_, h'⟩ else
    table (ks[C.coupons + ks.idxOf key - C.coupons]'(by have := List.idxOf_lt_length_iff.mpr h; omega))) = _
  simp only [Nat.not_lt.mpr (Nat.le_add_right C.coupons (ks.idxOf key)), ↓reduceDIte]
  rw [getElem_eq_of_idxOf ks (key := key) (by omega)]

theorem withKeys_lo : (withKeys C ks words table).lo = C.lo := rfl

end EvenDatumCore'

/-! ## The datum of the expansion at the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The added coupons of the route.** -/
abbrev plusKeysAt : List PlusKey := plusKeys (routeTable X R) (routeKeyData X R) ex

/-- **The datum of the expansion at the route** (Section 14.10, 'The expansion of the closed diagram'): the datum of the
route with the added coupons. -/
def plusCore : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding (routeKeyData X R).names
    (routeTable X R).alphabet.dim :=
  EvenDatumCore'.withKeys (routeDatumAt X R) (plusKeysAt X R ex) (plusWords (routeTable X R) (routeKeyData X R))
      (plusTable (routeTable X R) (routeKeyData X R))

theorem plusCore_root : (plusCore X R ex).root = routeRoot X := rfl

theorem plusCore_rootReading : (plusCore X R ex).rootReading = routeReading X := rfl

/-- **Every entry of the datum of the expansion lies in the field of the letters** (Section 14.10, 'The number field'):
the frame and the names are those of the route, the coupons are read in the field of the letters,
the genuine cups and caps have the entries `0` and `1`. -/
theorem plusCore_entries_range : ∀ z ∈ (plusCore X R ex).complexData.entries, z ∈ routeRange X := by
  have hframe := fun z (hz : z ∈ (frameDatumAt (routeResolution X) (routeRoot X) (routeReading X)).entries) =>
    mem_routeRange_of_frame X hz
  have hN := routeNameCarriers_range X R
  intro z hz
  exact oldFrameDatumAt_entries_mem (plusCore X R ex).resolution (2 * (routeKeyData X R).names.length)
    (plusCore X R ex).dim (plusCore X R ex).letterCarrier dualAt (plusCore X R ex).inputs
    (plusCore X R ex).letterReader (routeRange X) (starClosed_routeRange X) (routeRoot X) (routeReading X)
    (fun i p => hframe _ ((frameDatumAt _ _ _).mul_mem i p)) (fun i => hframe _ ((frameDatumAt _ _ _).unit_mem i))
    (fun g i j => hframe _ ((frameDatumAt _ _ _).slotAction_mem g i j))
    (fun i => hframe _ ((frameDatumAt _ _ _).root_mem i)) (fun i => hframe _ ((frameDatumAt _ _ _).reading_mem i))
    (fun x i => routeValues_mem X (.inl (.inr (.inl (x, i)))))
    (fun s i x t => routeValues_mem X (.inl (.inr (.inr ⟨s, i, x, t⟩))))
    (fun a => (hN (nameOf a)).1 (orientOf a)) (fun a => (hN (nameOf a)).2 (orientOf a))
    (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ _ => SymPlGH.FieldEntries.indicator _)
    (fun _ _ _ => SymPlGH.FieldEntries.indicator _) z hz

/-- **The datum of the expansion is read in the field of its letters.** -/
theorem plusCore_rangeSection : ∀ z ∈ (plusCore X R ex).complexData.entries,
    (routeLetters X).K.complexEmbedding (rangeSection (routeLetters X).K z) = z := fun z hz =>
  rangeSection_spec _ (plusCore_entries_range X R ex z hz)

/-- **The record datum of the expansion** in the field of the letters of the route. -/
abbrev plusRD : RecordDatum (routeLetters X).K :=
  (plusCore X R ex).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)

/-- **The laws of the record datum of the expansion** (Section 14.10): those of every even datum read through the
section of the embedding on its entries. -/
theorem plusRD_laws : (plusRD X R ex).Laws :=
  (plusCore X R ex).datum_laws (plusCore_rangeSection X R ex) (routeLetters X).conj_emb

end Route

end SymPlGH.Paper.Section14Record
