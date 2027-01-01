module

public import SymPlGH.Even.Direct.Route.RouteDatumRange
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTable
public import SymPlGH.Even.Direct.Route.RouteSelections
public import SymPlGH.Even.Direct.Route.RouteTypedSide
public import SymPlGH.Even.Direct.Route.RouteTableReps
public import SymPlGH.Even.Direct.White.WhitePetalFuseTable
public import SymPlGH.Even.Direct.Table.TableBankLetters

/-!
# The rails, the summed letters and the catalogue of the route datum

Lemma 14.37 (the summed letters are the letters of the two physical
rails), Lemma 14.34 (the coupons of the route catalogue), Section 14 (the physical part consists of the two strands
with
their COPY maps).

The rails of the route are the letters of the two strands (`routeRail`), read off the letters of the route before any
typing. A rail is a rail letter of the catalogue (`routeRailIn`); the bank letters are not rails
(`routeRail_bankLetter`). The summed letters of the route datum (`RouteCoupons.routeSm`) are the rail letters: no letter
off the rails, in particular no old letter, is summed (`routeSm_lo_of_rail`, `routeSm_lo_old`). The line letters are
the letters off the rails (`routeLine`), so the old letters are line letters (`routeLine_old`). The closures of the
charts are among the further labels of the catalogue (`routeClosureExtra`), the dual rails pass a name through the
coupons `routeRotIdx` with the entries of the table (`routeRotTable`), and the labels of the island cores are distinct
(`routeCoreNodup`). Every code of the route has a point (`routeX_nonempty`). The currents of the route, the bank
letters, are closed under the transports (`routeCur_closed`), and on an old word and a bank current the transport
coupon of the table is the transport of the route datum (`routeTransportEntries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The rails of the route** (Theorem 14.1): the letters of the two strands, read off the letters of the route. -/
def routeRail (a : Letter) : Bool :=
  decide (a.1 = (routeLetters X).letterCount ∨ a.1 = (routeLetters X).letterCount + 1)

/-- **The bank letters are not rails**: they are old letters, below the strands. -/
theorem routeRail_bankLetter : ∀ M ∈ (routeLetters X).bankLetterList, routeRail X (M, false) = false := by
  intro M hM
  obtain ⟨s, A, rfl⟩ := (routeLetters X).mem_bankLetterList.mp hM
  have h : (routeLetters X).bankN s A < (routeLetters X).letterCount :=
    List.mem_range.mp ((routeLetters X).bankKey_mem s A)
  simp only [routeRail, decide_eq_false_iff_not, not_or]
  omega

variable (R : RouteTyping)

/-- A letter is on the rails exactly when its name is a strand letter. -/
theorem routeRail_eq (a : Letter) :
    routeRail X a = decide (a.1 = (routeTable X R).L.strandL ∨ a.1 = (routeTable X R).L.strandR) := rfl

/-- The left strand letter is the letter count. -/
theorem routeStrandL_eq : (routeTable X R).L.strandL = (routeLetters X).letterCount := rfl

/-- The right strand letter is one past the letter count. -/
theorem routeStrandR_eq : (routeTable X R).L.strandR = (routeLetters X).letterCount + 1 := rfl

/-- The dual strand letters are on the rails. -/
theorem routeRail_strand (s : Bool) : routeRail X ((routeTable X R).L.strand s, true) = true := by
  cases s <;> simp [routeRail, PhysicalLabels.strand, routeStrandL_eq, routeStrandR_eq]

/-- The two strand letters are distinct. -/
theorem routeStrands_ne : (routeTable X R).L.strandL ≠ (routeTable X R).L.strandR := by
  rw [routeStrandL_eq, routeStrandR_eq]
  omega

/-- The rail letters of the route are the four strand letters. -/
theorem route_rail_letters : (routeKeyData X R).railLetters =
    [((routeTable X R).L.strandL, false), ((routeTable X R).L.strandL, true),
      ((routeTable X R).L.strandR, false), ((routeTable X R).L.strandR, true)] := rfl

/-- A letter of a strand is a rail letter of the catalogue in both orientations. -/
theorem mem_routeRailLetters {a : Letter} :
    a ∈ (routeKeyData X R).railLetters ↔ a.1 = (routeTable X R).L.strandL ∨ a.1 = (routeTable X R).L.strandR := by
  obtain ⟨n, o⟩ := a
  rw [route_rail_letters]
  cases o <;> simp

/-- **A rail is a rail letter of the catalogue** (for Lemma 14.13). -/
theorem routeRailIn : ∀ a, routeRail X a = true →
    RouteCoupons.nameLetterOf (κ := routeKeyData X R) ((routeDatumAt X R).lo a) ∈ (routeKeyData X R).railLetters := by
  intro a ha
  rw [routeRail_eq, decide_eq_true_iff] at ha
  have hname : a.1 ∈ (routeKeyData X R).names := by
    obtain ⟨hL, hR, -⟩ := routeNames_phys X R
    rcases ha with e | e <;> rw [e] <;> assumption
  rw [RouteCoupons.nameLetterOf_lo hname]
  exact (mem_routeRailLetters X R).mpr ha

/-- The table has an old letter: the key of the identity current of `Bank_L`. -/
theorem routeOldLetters_pos : 0 < (routeLetters X).letterCount :=
  Fintype.card_pos_iff.mpr ⟨.inl (.inr (.inl DL.identityBankLabel))⟩

/-- **The summed letter of a letter off the rails is not summed** (for Lemma 14.13): a name off the rails is not a rail
letter, and a letter off the names reads as the first name, an old letter. -/
theorem routeSm_lo_of_rail (y : Letter) (hy : routeRail X y = false) :
    RouteCoupons.routeSm (routeKeyData X R) ((routeDatumAt X R).lo y) = false := by
  rw [← (routeDatumAt X R).lo_canonLetter y]
  have hmem := canonName_mem (routeNames_pos X R) y.1
  unfold RouteCoupons.routeSm
  rw [decide_eq_false_iff_not, RouteCoupons.nameLetterOf_lo hmem, mem_routeRailLetters]
  by_cases hname : y.1 ∈ (routeKeyData X R).names
  · rw [show canonLetter (routeKeyData X R).names y = y from Prod.ext (canonName_of_mem hname) rfl]
    rw [routeRail_eq, decide_eq_false_iff_not] at hy
    exact hy
  · have hc : canonName (routeKeyData X R).names y.1 = 0 := by
      unfold canonName
      rw [ite_eq_right hname, routeKeyData_names]
      obtain ⟨n, hn⟩ : ∃ n, (routeLetters X).letterCount = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero (routeOldLetters_pos X).ne'
      change (List.range (routeLetters X).letterCount ++ _).headD 0 = 0
      rw [hn, List.range_succ_eq_map]
      rfl
    change ¬ (canonName (routeKeyData X R).names y.1 = _ ∨ canonName (routeKeyData X R).names y.1 = _)
    rw [hc, routeStrandL_eq, routeStrandR_eq]
    have := routeOldLetters_pos X
    omega

/-- **No old letter is summed** (for Lemma 14.13): the old letters are off the rails. -/
theorem routeSm_lo_old (y : Letter) (hy : y.1 ∈ (routeTable X R).oldLetters) :
    RouteCoupons.routeSm (routeKeyData X R) ((routeDatumAt X R).lo y) = false := by
  refine routeSm_lo_of_rail X R y ?_
  have h : y.1 < (routeLetters X).letterCount := List.mem_range.mp hy
  simp only [routeRail, decide_eq_false_iff_not, not_or]
  omega

/-- **The closures of the charts are further labels of the catalogue** (for Lemma 14.13). -/
theorem routeClosureExtra : ∀ s, ∀ ch ∈ (routeTable X R).charts s,
    (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch) ∈ (routeKeyData X R).extraLabels :=
  fun _ _ hch => List.mem_append_right _ (mem_closureLabels hch)

/-! ### The passages of the dual rails -/

/-- **The passage of the dual rail of a shore through a letter** (for Lemma 14.13): the coupon of
the catalogue at the key of
the canonical letter. -/
def routeRotIdx (s : Bool) (z : Letter) : Fin (routeDatumAt X R).coupons :=
  (routeCouponsAt X R).idx (CouponKey.rot s (canonLetter (routeKeyData X R).names z))
    (mem_keys_rot (routeKeyData X R) s (canonName_mem (routeNames_pos X R) z.1))

/-- The rotation coupon of the route at `z` has as input word the canonical letter of `z` followed
    by the flipped strand letter of `s`, and as output word these two letters in the opposite
    order. -/
theorem routeRotIdx_words (s : Bool) (z : Letter) :
    (routeDatumAt X R).couponWords (routeRotIdx X R s z) =
      ([canonLetter (routeKeyData X R).names z, ((routeTable X R).L.strand s, true)],
        [((routeTable X R).L.strand s, true), canonLetter (routeKeyData X R).names z]) :=
  (routeCouponsAt X R).idx_words _ _

/-- The input letters of the rotation coupon of the route at `z` are the letter of `z` followed by
    the letter of the flipped strand of `s`. -/
theorem route_rot_in (s : Bool) (z : Letter) :
    ((routeDatumAt X R).couponWords (routeRotIdx X R s z)).1.map (routeDatumAt X R).lo =
      [(routeDatumAt X R).lo z, (routeDatumAt X R).lo ((routeTable X R).L.strand s, true)] := by
  rw [routeRotIdx_words]
  simp [EvenDatumCore.lo_canonLetter]

/-- The output letters of the rotation coupon of the route at `z` are the letter of the flipped
    strand of `s` followed by the letter of `z`. -/
theorem route_rot_out (s : Bool) (z : Letter) :
    ((routeDatumAt X R).couponWords (routeRotIdx X R s z)).2.map (routeDatumAt X R).lo =
      [(routeDatumAt X R).lo ((routeTable X R).L.strand s, true), (routeDatumAt X R).lo z] := by
  rw [routeRotIdx_words]
  simp [EvenDatumCore.lo_canonLetter]

/-- **The passage of the dual rail has the entries of the table** at the passage of the strand (for Lemma 14.13). -/
theorem routeRotTable (s : Bool) (z : Letter) (hz : z.1 ∈ (routeKeyData X R).names) (o i : List ℕ) :
    (routeDatumAt X R).couponTable (routeRotIdx X R s z) o i = rotRailEntry (routeTable X R) s z o i := by
  have hc : canonLetter (routeKeyData X R).names z = z := Prod.ext (canonName_of_mem hz) rfl
  rw [routeRotIdx, (routeCouponsAt X R).idx_table]
  simp only [hc]
  rfl

/-! ### The line letters and the currents -/

/-- **The line letters of the route datum** (Lemma 13.23): the letters off the rails. -/
def routeLine (j : Fin (2 * (routeKeyData X R).names.length)) : Bool := !RouteCoupons.routeSm (routeKeyData X R) j

/-- **The old letters are line letters** (Lemma 13.23). -/
theorem routeLine_old (y : Letter) (hy : y.1 ∈ (routeTable X R).oldLetters) :
    routeLine X R ((routeDatumAt X R).lo y) = true := by
  rw [routeLine, routeSm_lo_old X R y hy]
  rfl

/-- **The currents of the route are closed under the transports of the route** (for Lemma 14.13): a
bank letter is a name,
and the letter transports keep the bank letters. -/
theorem routeCur_closed (M : ℕ) (hM : M ∈ (routeLetters X).bankLetterList) (x : Letter) :
    routeTr (routeKeyData X R) x M ∈ (routeLetters X).bankLetterList := by
  have hname : M ∈ (routeKeyData X R).names := by
    obtain ⟨s, A, rfl⟩ := (routeLetters X).mem_bankLetterList.mp hM
    exact routeNames_old X R _ ((routeLetters X).bankKey_mem s A)
  unfold routeTr
  rw [canonName_of_mem hname]
  exact (routeLetters X).letterTr_mem_bankLetterList _ hM

/-! ### The labels of the island cores -/

/-- The code of a kind of island core coupon among the island labels of the table. -/
def coreCode : CoreKind → ℕ
  | .cu s => s.toNat
  | .dp s => 2 + s.toNat
  | .sl s => 4 + s.toNat
  | .dl s => 6 + s.toNat
  | .cl s ch => 8 + 2 * ch + s.toNat

/-- The core code is injective. -/
theorem coreCode_injective : Function.Injective coreCode := by
  intro k k' h
  rcases k with ⟨s, ch⟩ | s | s | s | s <;> rcases k' with ⟨s', ch'⟩ | s' | s' | s' | s' <;>
    cases s <;> cases s' <;> simp [coreCode] at h ⊢ <;> omega

/-- The core label of the route table is the island label of the table inputs. -/
theorem route_core_label (k : CoreKind) :
    coreLabel (routeTable X R) (routeTable X R).islandLabel k = (routeTableInputs X).islandLabelAt (coreCode k) := by
  have hs : ∀ s, (routeTableInputs X).shoreBit ((routeTable X R).L.strand s) = s.toNat := fun s => by
    rw [((routeTableInputs X).replayTable_fit (route_fd X) R).strand s, (routeTableInputs X).shoreBit_strandLetter]
    cases s <;> rfl
  cases k with
  | cu s => exact congrArg (routeTableInputs X).islandLabelAt (hs s)
  | dp s => exact congrArg (fun b => (routeTableInputs X).islandLabelAt (2 + b)) (hs s)
  | sl s => exact congrArg (fun b => (routeTableInputs X).islandLabelAt (4 + b)) (hs s)
  | dl s => exact congrArg (fun b => (routeTableInputs X).islandLabelAt (6 + b)) (hs s)
  | cl s ch => exact congrArg (fun b => (routeTableInputs X).islandLabelAt (8 + 2 * ch + b)) (hs s)

/-- **The labels of the island cores are distinct** (for Lemma 14.13): the island labels of the table are numbered by
the kind, the shore and the chart, and the charts of a shore are distinct. -/
theorem routeCoreNodup : ((coreList (routeTable X R) (routeTable X R).islandLabel).map Prod.fst).Nodup := by
  have hcharts : ∀ s, ((routeTable X R).charts s).Nodup := fun s => by
    rw [((routeTableInputs X).replayTable_fit (route_fd X) R).charts s]
    unfold TableLabel.chartList TableLabel.numbersWhere
    exact List.Nodup.map TableLabel.number_injective (Finset.nodup_toList _)
  unfold coreList
  rw [List.map_map]
  have hinj : Function.Injective (Prod.fst ∘ fun k => (coreLabel (routeTable X R) (routeTable X R).islandLabel k, k)) :=
    fun k k' h => coreCode_injective (by
      have h' : coreLabel (routeTable X R) (routeTable X R).islandLabel k =
          coreLabel (routeTable X R) (routeTable X R).islandLabel k' := h
      rw [route_core_label, route_core_label] at h'
      simpa [EvenTableInputs.islandLabelAt] using h')
  refine List.Nodup.map hinj ?_
  unfold coreKinds
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine List.Nodup.append ?_ ?_ ?_
  · refine List.Nodup.append (by simp) (List.Nodup.map (fun a b h => by injection h) (hcharts false)) ?_
    intro k hk hk'
    obtain ⟨ch, -, rfl⟩ := List.mem_map.mp hk'
    simp at hk
  · refine List.Nodup.append (by simp) (List.Nodup.map (fun a b h => by injection h) (hcharts true)) ?_
    intro k hk hk'
    obtain ⟨ch, -, rfl⟩ := List.mem_map.mp hk'
    simp at hk
  · intro k hk hk'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hk hk'
    rcases hk with (rfl | rfl | rfl | rfl) | ⟨ch, -, rfl⟩ <;>
      rcases hk' with (h | h | h | h) | ⟨ch', -, h⟩ <;> simp_all

/-! ### The points of the codes -/

/-- Every code of the route has a point. -/
theorem routeX_nonempty (s : VariantCode D DL DR C) : Nonempty ((routeFamily X).X s) := by
  rcases s with v | b
  · exact ⟨(SymPlGH.Envelope.fieldReaderClass _ ⟨0, C.positive⟩ :
      EntranceCodeType D (L := L) (T := T) DR .classCode)⟩
  · cases b
    · exact ⟨(DL.root : EntranceCodeType D (L := L) (T := T) DR .left)⟩
    · exact ⟨(DR.root : EntranceCodeType D (L := L) (T := T) DR .right)⟩

/-! ### The transports through old words -/

/-- A bank letter is an old letter of the table. -/
theorem routeBankLetter_old {M : ℕ} (hM : M ∈ (routeLetters X).bankLetterList) : M ∈ (routeTable X R).oldLetters := by
  obtain ⟨s, A, rfl⟩ := (routeLetters X).mem_bankLetterList.mp hM
  exact (routeLetters X).bankKey_mem s A

variable (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)

/-- **The running currents of the route through an old word are those of the letters** and stay bank letters
(for Lemma 14.13): the transport of the route reads the canonical letter and name, which are the
letter and the current. -/
theorem routeTrW (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters) (M : ℕ)
    (hM : M ∈ (routeLetters X).bankLetterList) :
    trW (routeTr (routeKeyData X R)) Y M = trW (routeLetters X).letterTr Y M ∧
      trW (routeLetters X).letterTr Y M ∈ (routeLetters X).bankLetterList := by
  induction Y with
  | nil => exact ⟨rfl, hM⟩
  | cons x Y ih =>
    obtain ⟨e, hb⟩ := ih fun a ha => hY a (List.mem_cons_of_mem _ ha)
    have hx : x.1 ∈ (routeKeyData X R).names := routeNames_old X R _ (hY x List.mem_cons_self)
    have hN : trW (routeLetters X).letterTr Y M ∈ (routeKeyData X R).names :=
      routeNames_old X R _ (routeBankLetter_old X R hb)
    refine ⟨?_, (routeLetters X).letterTr_mem_bankLetterList x hb⟩
    simp only [trW, e]
    unfold routeTr
    rw [show canonLetter (routeKeyData X R).names x = x from Prod.ext (canonName_of_mem hx) rfl,
      canonName_of_mem hN]
    rfl

/-- **The transport coupon of the table on a transport shape is the fold of the letter transports**
(for Lemma 14.13). -/
theorem routeTransport_coupon (Y : Word) (M : ℕ) :
    (routeTable X R).alphabet.coupon (routeTable X R).transportLabel (Y ++ [(M, false)])
        ((trW (routeLetters X).letterTr Y M, false) :: Y) =
      tableTransportFold (routeLetters X).dim (routeLetters X).letterTr (routeLetters X).letterTransportEntry Y M := by
  rw [ReplayTable.alphabet_coupon_transportLabel]
  change (routeTableInputs X).tableCoupon tableTransportLabel _ _ = _
  rw [(routeTableInputs X).tableCoupon_transport]
  change (routeLetters X).tableTransport _ _ = _
  rw [(routeLetters X).tableTransport_of_ne_nil (U := Y ++ [(M, false)]) (by simp), tableTransportEntry_shape]

/-- **The letter transport of the route is the letter transport of the table** at an old letter and a bank current
(for Lemma 14.13). -/
theorem routeLeafE (x : Letter) (hx : x.1 ∈ (routeTable X R).oldLetters) (N : ℕ)
    (hN : N ∈ (routeLetters X).bankLetterList) (n a' a m : ℕ) (hm : m < (routeLetters X).dim N) :
    RouteCoupons.leafE (κ := routeKeyData X R) x N [n, a'] [a, m] =
      (routeLetters X).letterTransportEntry x N [n, a'] [a, m] := by
  have hxn : x.1 ∈ (routeKeyData X R).names := routeNames_old X R _ hx
  have hNn : N ∈ (routeKeyData X R).names := routeNames_old X R _ (routeBankLetter_old X R hN)
  unfold RouteCoupons.leafE
  rw [show canonLetter (routeKeyData X R).names x = x from Prod.ext (canonName_of_mem hxn) rfl,
    canonName_of_mem hNn]
  change (routeTable X R).alphabet.coupon (routeTable X R).transportLabel ([x] ++ [(N, false)])
    ((trW (routeLetters X).letterTr [x] N, false) :: [x]) [n, a'] [a, m] = _
  rw [routeTransport_coupon]
  simp only [tableTransportFold, trW, List.cons.injEq, and_true]
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro b _ hb
    have : ¬ b.val = m := fun e => hb (Fin.ext e)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The datum letter of a bank current has the dimension of the current in the table. -/
theorem routeLetterDim_bank {N : ℕ} (hN : N ∈ (routeLetters X).bankLetterList) :
    ((routeDatumAt X R).datum f conj).letterDim ((routeDatumAt X R).lo (N, false)) = (routeLetters X).dim N := by
  have hNo := routeBankLetter_old X R hN
  change (routeDatumAt X R).dim ((routeDatumAt X R).lo (N, false)) = _
  rw [(routeDatumAt X R).dim_lo (routeNames_old X R _ hNo), routeTable_dim_old X R hNo]
  rfl

/-- **The transport of the route through an old word is the fold of the table** (for Lemma 14.13), on a bank current. -/
theorem routeTransportEntry_fold :
    ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters) → ∀ M ∈ (routeLetters X).bankLetterList,
      transportEntry (fun N => (routeDatumAt X R).lo (N, false)) (routeTr (routeKeyData X R))
          ((routeDatumAt X R).datum f conj).letterDim (RouteCoupons.leafE (κ := routeKeyData X R)) Y M =
        tableTransportFold (routeLetters X).dim (routeLetters X).letterTr (routeLetters X).letterTransportEntry Y M
  | [], _, _, _ => rfl
  | x :: Y, hY, M, hM => by
    have hY' : ∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters := fun a ha => hY a (List.mem_cons_of_mem _ ha)
    have hx : x.1 ∈ (routeTable X R).oldLetters := hY x List.mem_cons_self
    have ih : ∀ o i, transportEntry (fun N => (routeDatumAt X R).lo (N, false)) (routeTr (routeKeyData X R))
        ((routeDatumAt X R).datum f conj).letterDim (RouteCoupons.leafE (κ := routeKeyData X R)) Y M o i =
          tableTransportFold (routeLetters X).dim (routeLetters X).letterTr (routeLetters X).letterTransportEntry
            Y M o i :=
      fun o i => congrFun (congrFun (routeTransportEntry_fold Y hY' M hM) o) i
    obtain ⟨e, hb⟩ := routeTrW X R Y hY' M hM
    funext o i
    match o, i with
    | n :: a' :: o', a :: i' =>
      simp only [transportEntry, tableTransportFold, ih]
      rw [e, Fin.sum_univ_eq_sum_range (fun m => RouteCoupons.leafE (κ := routeKeyData X R) x
        (trW (routeLetters X).letterTr Y M) [n, a'] [a, m] * tableTransportFold (routeLetters X).dim
          (routeLetters X).letterTr (routeLetters X).letterTransportEntry Y M (m :: o') i'),
        Fin.sum_univ_eq_sum_range (fun m => (routeLetters X).letterTransportEntry x
          (trW (routeLetters X).letterTr Y M) [n, a'] [a, m] * tableTransportFold (routeLetters X).dim
            (routeLetters X).letterTr (routeLetters X).letterTransportEntry Y M (m :: o') i'),
        routeLetterDim_bank X R f conj hb]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [routeLeafE X R x hx _ hb n a' a m (Finset.mem_range.mp hm)]
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _, [] => rfl

/-- **The entries of the transport coupon of the table at a guarded word** (for Lemma 14.13): on an old word and a bank
current, the transport coupon of the table is the transport of the route datum. -/
theorem routeTransportEntries (Y : Word) (M : ℕ) (hY : ∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters)
    (hM : M ∈ (routeLetters X).bankLetterList) :
    (routeTable X R).alphabet.coupon (routeTable X R).transportLabel (Y ++ [(M, false)])
        ((trW (routeTr (routeKeyData X R)) Y M, false) :: Y) =
      transportEntry (fun N => (routeDatumAt X R).lo (N, false)) (routeTr (routeKeyData X R))
        ((routeDatumAt X R).datum f conj).letterDim (RouteCoupons.leafE (κ := routeKeyData X R)) Y M := by
  rw [(routeTrW X R Y hY M hM).1, routeTransport_coupon, routeTransportEntry_fold X R f conj Y hY M hM]

end SymPlGH.Record.Direct
