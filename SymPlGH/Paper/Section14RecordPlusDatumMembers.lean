module

public import SymPlGH.Paper.Section14RecordPlusDatumKitMembers
public import SymPlGH.Paper.Section14RecordPlusEntryProbeDatum

/-!
# Every coupon of the expansion is zero or a bank member (Lemma 14.35 at `D⁺`)

Every coupon of the datum of the expansion `D⁺` at the kit (Section 14.10, 'The expansion of the closed diagram') reads
zero or is a bank member at the placements of the codes and of the names of the route (`plusCore_couponsMem`): a
coupon of the route (`plusOld_mem`); a crossing of the colour wire of a side or of its dual with a letter of a name
(`plusCross_mem_of`); the equality tensor of a rail letter with two legs (`plusEq2_mem`); the adjoint of a coupon of
the route (`plusAdj_mem`); a bend of a state of the route, or its adjoint (`plusBend_mem`); and the further keys of
the kit (`plusKit_mem`). So every coupon of the typed datum of the expansion reads zero or is a bank member
(`plusTD_couponsMem`, Lifts: the typed coupons at every lift and the retypings), the hypothesis on the coupons of the
family of Lemma 14.35 at `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)
/-- The key data of the route at its typing. -/
local notation "κR" => routeKeyData X (routeTyping X)
/-- The placements of the names of the route at its typing. -/
local notation "𝐏𝐋" => routeNamePl₀ X (routeTyping X) (routeLetters X).ι (routeLetters X).ι_emb
/-- The datum of the expansion at the kit. -/
local notation "𝐂" => plusCore X (routeTyping X) (kitExtra X B V)

/-- The coupon of the datum of the expansion past the coupons of the route reads the words and entries of its key. -/
theorem plusCore_key (k : Fin (𝐂).coupons) (h : ¬ k.val < (routeDatumAt X (routeTyping X)).coupons) :
    ∃ key ∈ plusKeysAt X (routeTyping X) (kitExtra X B V), (𝐂).couponWords k = plusWords (𝕋) (κR) key ∧
      (𝐂).couponTable k = plusTable (𝕋) (κR) key := by
  have hlt : k.val - (routeDatumAt X (routeTyping X)).coupons < (plusKeysAt X (routeTyping X) (kitExtra X B V)).length := by
    have := k.isLt
    change k.val < (routeDatumAt X (routeTyping X)).coupons + (plusKeysAt X (routeTyping X) (kitExtra X B V)).length
      at this
    omega
  refine ⟨_, List.getElem_mem hlt, ?_, ?_⟩
  · show (if h' : k.val < (routeDatumAt X (routeTyping X)).coupons then _ else _) = _
    rw [dite_eq_right h]
  · show (if h' : k.val < (routeDatumAt X (routeTyping X)).coupons then _ else _) = _
    rw [dite_eq_right h]

set_option maxHeartbeats 1600000 in
/-- **Every coupon of the datum of the expansion at the kit reads zero or is a bank member** (Lemma 14.35 at `D⁺`;
Section 14.10, 'The expansion of the closed diagram'), at the placements of the codes and of the names of the route:
the coupons of the route, the crossings, the equality tensors of the rail letters, the adjoints of the coupons of the
route, the bent states and their adjoints, and the further keys of the kit. -/
theorem plusCore_couponsMem :
    (𝐂).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
      (plusFamilyPl X (routeTyping X) (kitExtra X B V)) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) := by
  intro k
  by_cases h : k.val < (routeDatumAt X (routeTyping X)).coupons
  · exact plusOld_mem X (routeTyping X) (kitExtra X B V) ⟨k.val, h⟩ k (Fin.ext rfl)
  obtain ⟨key, hkey, hw, ht⟩ := plusCore_key X B V k h
  unfold plusKeysAt plusKeys at hkey
  rcases List.mem_append.mp hkey with hkey | hkey
  · rcases List.mem_append.mp hkey with hkey | hkey
    · rcases List.mem_append.mp hkey with hkey | hkey
      · rcases List.mem_append.mp hkey with hkey | hkey
        · -- the crossings
          obtain ⟨s, -, hkey⟩ := List.mem_flatMap.mp hkey
          obtain ⟨c, -, hkey⟩ := List.mem_flatMap.mp hkey
          obtain ⟨dir, -, hkey⟩ := List.mem_flatMap.mp hkey
          obtain ⟨inv, -, hkey⟩ := List.mem_flatMap.mp hkey
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hkey
          exact plusCross_mem_of X (routeTyping X) (kitExtra X B V) s c dir inv y (mem_nameLetters.mp hy) k hw ht
        · -- the equality tensors of the rail letters
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hkey
          exact Or.inr (plusEq2_mem X (routeTyping X) (kitExtra X B V) a k hw ht)
      · -- the adjoints of the coupons of the route
        obtain ⟨key', hkey', rfl⟩ := List.mem_map.mp hkey
        exact plusAdj_mem X (routeTyping X) (kitExtra X B V) key' hkey' k hw ht
    · -- the bent states and their adjoints
      obtain ⟨key', hkey', hkey⟩ := List.mem_flatMap.mp hkey
      rcases key' with ⟨l, u, w⟩ | _ | _ | _ | _ | _
      · rcases u with _ | ⟨a, u⟩
        · dsimp only at hkey
          obtain ⟨n, hn, hkey⟩ := List.mem_flatMap.mp hkey
          obtain ⟨left, -, hkey⟩ := List.mem_flatMap.mp hkey
          obtain ⟨adj, -, rfl⟩ := List.mem_map.mp hkey
          exact plusBend_mem X (kitExtra X B V) l w n left adj hkey'
            (Nat.lt_succ_iff.mp (List.mem_range.mp hn)) k hw ht
        · dsimp only at hkey
          exact absurd hkey List.not_mem_nil
      all_goals (dsimp only at hkey; exact absurd hkey List.not_mem_nil)
  · -- the further keys of the kit
    exact plusKit_mem X B V hkey k hw ht

/-- **Every coupon of the typed datum of the expansion at the kit reads zero or is a bank member** (Lemma 14.35 at
`D⁺`; Lifts: the typed coupons at every lift and the retypings of the letters), at the placements of the codes and of
the typed names of the route. -/
theorem plusTD_couponsMem :
    (typedRouteAt X (routeTyping X)
        (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (𝐂).coupons (κR).names))
        (plusTypedWords X (routeTyping X) (kitExtra X B V)) (plusTypedTable X (routeTyping X) (kitExtra X B V))
        (𝐂).table_algebraic).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
      (typedCodePl X (routeTyping X) _ _ _ _) (routeNamePl X (routeTyping X) (routeLetters X).ι (routeLetters X).ι_emb) :=
  typedRouteAt_couponsMem X (routeTyping X) _ _ _ _ (plusTypedCouponsOf X (routeTyping X) (kitExtra X B V))
    (plusCore_rangeSection X (routeTyping X) (kitExtra X B V)) (plusTD_rangeSection X (routeTyping X) (kitExtra X B V))
    (plusFamilyPl X (routeTyping X) (kitExtra X B V)) (plusCore_couponsMem X B V)

end Route

end SymPlGH.Paper.Section14Record
