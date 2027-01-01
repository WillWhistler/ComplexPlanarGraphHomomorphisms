module

public import SymPlGH.Paper.Section14RecordPlusEntryClosureNatural
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeForced
public import SymPlGH.Paper.Section14RecordPlusEvalKit

/-!
# The inclusion of a bank wire against the closure entry of the island table (Section 14.10; Lemma 14.37)

At the kit the closure entry of the island table at the label of the closure of a bank wire, from the string of the
bank wire to `[Aᵛ, A]`, is the coupon of the closure key of the wire (`kitCloseTable_bank`): every closure key of that
label with these words is that key. The coupon of the inclusion has the zero term at every label but `1` at every lift
of the typed datum (`plusInclusion_liftTerm_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

theorem findSome?_eq_some_of_forall {α β : Type} {f : α → Option β} {b : β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = none ∨ f a = some b) → (∃ a ∈ l, f a = some b) → l.findSome? f = some b
  | [], _, ⟨_, ha, _⟩ => absurd ha List.not_mem_nil
  | a :: l, h, ⟨c, hc, hfc⟩ => by
      rw [List.findSome?_cons]
      rcases h a List.mem_cons_self with ha | ha
      · rw [ha]
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [ha] at hfc; cases hfc
        · exact findSome?_eq_some_of_forall (fun x hx => h x (List.mem_cons_of_mem _ hx)) ⟨c, hc, hfc⟩
      · rw [ha]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

theorem colourAt_inj {s s' : Bool} (h : colourAt X (routeTyping X) s' false = colourAt X (routeTyping X) s false) :
    s' = s := by
  have h1 : (routeTable X (routeTyping X)).L.strand s' = (routeTable X (routeTyping X)).L.strand s :=
    congrArg Prod.fst h
  cases s <;> cases s'
  · rfl
  · exact absurd h1.symm (routeStrands_ne X (routeTyping X))
  · exact absurd h1 (routeStrands_ne X (routeTyping X))
  · rfl

/-- **The closure entry of the island table at a bank wire is the coupon of its closure key.** -/
theorem kitCloseTable_bank (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) :
    kitCloseTable X B V (kitCloseLabel X B V s b) (B.wl b)
        [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] =
      plusCouponAt X (routeTyping X) (kitExtra X B V) (keyAt X (routeTyping X) (kitExtra X B V)
        (closureKey X B V s b false) (B.wl b) [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false])
        (B.wl b) [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] := by
  have hmem : closureKey X B V s b false ∈ plusKeysAt X (routeTyping X) (kitExtra X B V) :=
    extra_mem_plusKeys _ _ _ (closureKey_mem_kitExtra X B V s hb false)
  have hwd₀ : plusWords (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)) (closureKey X B V s b false) =
      (B.wl b, [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false]) := by
    rw [closureKey_eq]
    simp only [plusWords, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (keyAt_isSome X (routeTyping X) (kitExtra X B V) hmem hwd₀)
  have he0 := plusCouponAt_keyAt X (routeTyping X) (kitExtra X B V) hk
  rw [he0]
  unfold kitCloseTable
  refine findSome?_eq_some_of_forall ?_ ⟨(kitCloseLabel X B V s b, closureKey X B V s b false), ?_, ?_⟩
  · intro p hp
    by_cases hl : p.1 = kitCloseLabel X B V s b
    · rw [if_pos hl]
      unfold kitCloseKeys at hp
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨s', -, b', hb', hp⟩ := hp
      rcases hp with rfl | rfl
      · cases hka : keyAt X (routeTyping X) (kitExtra X B V) (closureKey X B V s' b' false) (B.wl b)
            [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] with
        | none =>
            left
            rfl
        | some k' =>
            right
            have hw := hka
            unfold keyAt at hw
            split_ifs at hw with hc
            have hwd : plusWords (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X))
                (closureKey X B V s' b' false) = (B.wl b',
                  [colourAt X (routeTyping X) s' true, colourAt X (routeTyping X) s' false]) := by
              rw [closureKey_eq]
              simp only [plusWords, Bool.false_eq_true, ↓reduceIte]
            rw [hwd] at hc
            obtain ⟨hwl, hcol⟩ := Prod.mk.inj hc.2
            have hs : s' = s := colourAt_inj X (List.cons.inj (List.cons.inj hcol).2).1
            subst hs
            have hkey : closureKey X B V s' b' false = closureKey X B V s' b false := by
              rw [closureKey_eq, closureKey_eq, hwl]
              exact congrArg (fun l => PlusKey.tab l (B.wl b) _ false) hl
            rw [hkey] at hka
            rw [← hka]
            exact he0
      · left
        have hnone : keyAt X (routeTyping X) (kitExtra X B V) (closureKeyU X B V s' b' false) (B.wl b)
            [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] = none := by
          unfold keyAt
          rw [dif_neg]
          rintro ⟨-, hc⟩
          have hwd : plusWords (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X))
              (closureKeyU X B V s' b' false) = (WordNode.dualWord (B.wl b'),
                [colourAt X (routeTyping X) s' true, colourAt X (routeTyping X) s' false]) := by
            rw [closureKeyU_eq]
            simp only [plusWords, Bool.false_eq_true, ↓reduceIte]
          rw [hwd, V.bankWord s' b' hb', V.bankWord s b hb] at hc
          simp [WordNode.dualWord] at hc
        simp only
        rw [hnone]
        rfl
    · left
      rw [if_neg hl]
  · unfold kitCloseKeys
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨s, by cases s <;> simp, b, hb, Or.inl rfl⟩
  · simp only [if_true]
    exact he0

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **The coupon of the inclusion of a bank wire has the zero term at every label but `1`**, at every lift of the
typed datum of `D⁺`, with the twisted resolutions. -/
theorem plusInclusion_liftTerm_eq_zero (s : Bool) (b : ℕ)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).inclusion s (b, false) = some k)
    (readers : Fin (plusRD X (routeTyping X) (kitExtra X B V)).letters → ℕ)
    (Θ : Equiv.Perm (ClassVariant D DL DR C) → ∀ a, Fin (readers a) →
      Matrix ((plusTDatum X (routeTyping X) (kitExtra X B V)).Reg ×
        WordIdx (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).dim [a])
        ((plusTDatum X (routeTyping X) (kitExtra X B V)).Reg ×
        WordIdx (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).dim [a])
        (routeLetters X).K.K)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (g : (plusTDatum X (routeTyping X) (kitExtra X B V)).Perms)
    (hg : g ≠ 1) :
    Expr.liftTerm ((plusTDatum X (routeTyping X) (kitExtra X B V)).regAlgebra
        (plusTD_laws X (routeTyping X) (kitExtra X B V)))
      (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).dim
      (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).σ
      ((routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).passage
        (plusTD_laws X (routeTyping X) (kitExtra X B V)))
      (routeMat (plusCore X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜)
      (twistedResolution (plusTDatum X (routeTyping X) (kitExtra X B V))
        (plusTwist X (routeTyping X) (kitExtra X B V))) readers Θ ρ (Expr.coupon k) g = 0 :=
  liftTerm_coupon_eq_zero_of_liftNatural (plusTD_laws X (routeTyping X) (kitExtra X B V)) _ _ _ _
    (plusTwist X (routeTyping X) (kitExtra X B V)) readers Θ
    (fun t => (plusTwist_laws X (routeTyping X) (kitExtra X B V)).mul_adj t) ρ k
    (plusInclusion_liftNatural X B V s b h ρ) g hg

end SymPlGH.Paper.Section14Record
