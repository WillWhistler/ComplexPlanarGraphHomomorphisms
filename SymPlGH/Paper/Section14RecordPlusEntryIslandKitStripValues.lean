module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitStripCross
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitStripSquare
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitProd

/-!
# The values of the strip step at the kit (Lemma 14.37, Section 14.10)

The enlarged strip of a side on a word `Y` reads, on indices, the passage of the strand through `Y`, the strip coupon
of the chain and the passage through `Yᵛ` (`stripValue_of_law`). At the kit the passage of the strand through `Y`,
entering and leaving on the leg `Aᵛ`, is the value of the crossing of the dual colour wire with `Y` from its left, and
the passage through `Yᵛ`, on the leg `A`, the value of the crossing of the colour wire with `Yᵛ` from its right; both
are plain (`kit_strip_crossL`, `kit_strip_crossR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Section14RecordKit
open scoped BigOperators

section Generic

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {dim : Fin n → ℕ}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜} {aV a : Fin n}

theorem idxList_single {b : Fin n} (x : WordIdx dim [b]) : idxList dim [b] x = [x.1.val] := rfl

theorem idxList_enlarged (m : WordIdx dim [aV, aV, a]) :
    idxList dim [aV, aV, a] m = [(railLegV aV a m).1.val, (railLegC aV a m).1.val, (railLegA aV a m).1.val] := by
  obtain ⟨z, c, x, ⟨⟩⟩ := m
  rfl

theorem idxList_tri_symm (Y M W : List (Fin n)) (y : WordIdx dim Y) (m : WordIdx dim M) (w : WordIdx dim W) :
    idxList dim (Y ++ (M ++ W)) (triMk Y M W y m w) = idxList dim Y y ++ (idxList dim M m ++ idxList dim W w) := by
  rw [idxList_append, idxList_append]
  simp [triMk]

theorem idxList_append_symm (u v : List (Fin n)) (x : WordIdx dim u) (y : WordIdx dim v) :
    idxList dim (u ++ v) ((appendEquiv dim u v).symm (x, y)) = idxList dim u x ++ idxList dim v y := by
  rw [idxList_append]
  simp

/-- **The enlarged strip on indices** (the form of the strip step): its value is the passage through `Y`, the strip
coupon of the chain and the passage through `Yᵛ`, when its entries are. -/
theorem stripValue_of_law {Y Yv : List (Fin n)} (E : OExpr S [aV, aV, a] (Y ++ ([aV, aV, a] ++ Yv)))
    {F : List ℕ → List ℕ → 𝕜} (hE : ExpValue dim mat E F) (Dn : List ℕ → ℕ → ℕ → List ℕ → 𝕜)
    (St : ℕ → List ℕ → ℕ → List ℕ → 𝕜) (D'n : ℕ → List ℕ → List ℕ → ℕ → 𝕜)
    (hlaw : ∀ (yo : WordIdx dim Y) (yo' : WordIdx dim Yv) (m z : WordIdx dim [aV, aV, a]),
      F (idxList dim Y yo ++ (idxList dim [aV, aV, a] m ++ idxList dim Yv yo')) (idxList dim [aV, aV, a] z) =
        ∑ yi : WordIdx dim Y, ∑ yi' : WordIdx dim Yv,
          Dn (idxList dim Y yo) (railLegV aV a m).1.val (railLegV aV a z).1.val (idxList dim Y yi) *
            St (railLegC aV a z).1.val (idxList dim Y yi) (railLegC aV a m).1.val (idxList dim Yv yi') *
            D'n (railLegA aV a m).1.val (idxList dim Yv yo') (idxList dim Yv yi') (railLegA aV a z).1.val) :
    ∀ m z, Expr.value dim mat E m z = ∑ yi, ∑ yi',
      (fun (yo : WordIdx dim Y) (x zz : WordIdx dim [aV]) (yi : WordIdx dim Y) =>
          Dn (idxList dim Y yo) x.1.val zz.1.val (idxList dim Y yi))
          (triL Y [aV, aV, a] Yv m) (railLegV aV a (triM Y [aV, aV, a] Yv m)) (railLegV aV a z) yi *
        (fun (zC : WordIdx dim [aV]) (yi : WordIdx dim Y) (c' : WordIdx dim [aV]) (yi' : WordIdx dim Yv) =>
          St zC.1.val (idxList dim Y yi) c'.1.val (idxList dim Yv yi'))
          (railLegC aV a z) yi (railLegC aV a (triM Y [aV, aV, a] Yv m)) yi' *
        (fun (xA : WordIdx dim [a]) (yo yi : WordIdx dim Yv) (x : WordIdx dim [a]) =>
          D'n xA.1.val (idxList dim Yv yo) (idxList dim Yv yi) x.1.val)
          (railLegA aV a (triM Y [aV, aV, a] Yv m)) (triR Y [aV, aV, a] Yv m) yi' (railLegA aV a z) := by
  intro m z
  rw [hE, idxList_append, idxList_append]
  exact hlaw _ _ _ z

theorem wordIdx_single_ext {b : Fin n} {x y : WordIdx dim [b]} (h : x.1.val = y.1.val) : x = y := by
  obtain ⟨x, ⟨⟩⟩ := x
  obtain ⟨y, ⟨⟩⟩ := y
  simp only [Prod.mk.injEq, and_true]
  exact Fin.ext h

/-- **The strip coupon against the copy of the colour** (the form `hstrip` of the strip step). -/
theorem stripCopy_of_values (hd : dim a = dim aV) {Y Yv : List (Fin n)} (cp : Expr S [aV] [a])
    (hcp : ∀ o i, Expr.value dim mat cp o i = if o.1.val = i.1.val then 1 else 0)
    (V : OExpr S [a] (Y ++ ([a] ++ Yv))) (St : ℕ → List ℕ → ℕ → List ℕ → 𝕜)
    (hV : ∀ (yi : WordIdx dim Y) (c'' : WordIdx dim [a]) (yi' : WordIdx dim Yv) (c₀ : WordIdx dim [a]),
      Expr.value dim mat V (triMk Y [a] Yv yi c'' yi') c₀ =
        St c₀.1.val (idxList dim Y yi) c''.1.val (idxList dim Yv yi')) :
    ∀ zC yi c'' yi', ∑ c', (fun (zC : WordIdx dim [aV]) (yi : WordIdx dim Y) (c' : WordIdx dim [aV])
        (yi' : WordIdx dim Yv) => St zC.1.val (idxList dim Y yi) c'.1.val (idxList dim Yv yi')) zC yi c' yi' *
        Expr.value dim mat cp c'' c' =
      ∑ c₀, Expr.value dim mat V (triMk Y [a] Yv yi c'' yi') c₀ * Expr.value dim mat cp c₀ zC := by
  intro zC yi c'' yi'
  simp only [hcp, hV, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single (railE hd c'') (fun x hx => if_neg (fun h => hx (wordIdx_single_ext
      (by rw [railE_val]; exact h.symm)))),
    Fintype.sum_eq_single (railE hd.symm zC) (fun x hx => if_neg (fun h => hx (wordIdx_single_ext
      (by rw [railE_val]; exact h))))]
  have e1 : ((railE hd) c'').1.val = c''.1.val := rfl
  have e2 : ((railE hd.symm) zC).1.val = zC.1.val := rfl
  rw [e1, e2, if_pos rfl, if_pos rfl]

/-- **A crossing from the left with the entries of the passage of a word is the passage block** on the leg `Aᵛ`. -/
theorem railPassBlock_of_mapRepL {N : ℕ} (g : Blocks 𝕜) (hiL : Fin n → Letter) (lo : Letter → Fin n) {Yw : Word}
    (hU : (Yw.map lo).map hiL = Yw) (E : OExpr S ([aV] ++ Yw.map lo) (Yw.map lo ++ [aV]))
    (hE : MapRep dim mat E (fun o i => wordBlock N g Yw (o.getD Yw.length 0) (i.headD 0) (o.take Yw.length) i.tail))
    (m₁ : WordIdx dim (Yw.map lo)) (m₂ : WordIdx dim [aV]) (q₁ : WordIdx dim [aV]) (q₂ : WordIdx dim (Yw.map lo)) :
    Expr.value dim mat E ((appendEquiv dim (Yw.map lo) [aV]).symm (m₁, m₂))
        ((appendEquiv dim [aV] (Yw.map lo)).symm (q₁, q₂)) =
      railPassBlock dim N g hiL (Yw.map lo) m₁ m₂ q₁ q₂ := by
  rw [hE, idxList_append_symm, idxList_append_symm, idxList_single, idxList_single]
  have hl : (idxList dim (Yw.map lo) m₁).length = Yw.length := by rw [length_idxList, List.length_map]
  unfold railPassBlock
  rw [hU]
  simp only [List.headD_cons, List.tail_cons, List.singleton_append]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self, ← hl, List.take_left]
  rfl

/-- **A crossing from the right with the entries of the passage of a word is the passage block** on the leg `A`. -/
theorem railPassBlock_of_mapRepR {N : ℕ} (g : Blocks 𝕜) (hiL : Fin n → Letter) (lo : Letter → Fin n) {Yw : Word}
    (hU : (Yw.map lo).map hiL = Yw) (E : OExpr S (Yw.map lo ++ [a]) ([a] ++ Yw.map lo))
    (hE : MapRep dim mat E (fun o i => wordBlock N g Yw (i.getD Yw.length 0) (o.headD 0) o.tail (i.take Yw.length)))
    (m₁ : WordIdx dim [a]) (m₂ : WordIdx dim (Yw.map lo)) (q₁ : WordIdx dim (Yw.map lo)) (q₂ : WordIdx dim [a]) :
    Expr.value dim mat E ((appendEquiv dim [a] (Yw.map lo)).symm (m₁, m₂))
        ((appendEquiv dim (Yw.map lo) [a]).symm (q₁, q₂)) =
      railPassBlock dim N g hiL (Yw.map lo) m₂ q₂ m₁ q₁ := by
  rw [hE, idxList_append_symm, idxList_append_symm, idxList_single, idxList_single]
  have hl : (idxList dim (Yw.map lo) q₁).length = Yw.length := by rw [length_idxList, List.length_map]
  unfold railPassBlock
  rw [hU]
  simp only [List.headD_cons, List.tail_cons, List.singleton_append]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self, ← hl, List.take_left]
  rfl

end Generic

section KitBV

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐂" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐐" => plusDataKit X B V
set_option hygiene false in
local notation "𝐋" => routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
set_option hygiene false in
local notation "𝐏" => (routeLifted (plusTD X (routeTyping X) (kitExtra X B V))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).passage
  (plusTD_laws X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐀𝐕" => 𝐐.X.letterOf ((𝐂).colourLetter s true)
set_option hygiene false in
local notation "𝐀𝐚" => 𝐐.X.letterOf ((𝐂).colourLetter s false)
set_option hygiene false in
local notation "𝐡" => RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X))

theorem plainAt_castTarget_castSource {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {dim : Fin n → ℕ}
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H] {σ : Fin n → H}
    {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
    {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜} {u u' v v' : List (Fin n)}
    (hu : u = u') (hv : v = v') (e : Expr S u v) (h : PlainAt dim σ P mat e) :
    PlainAt dim σ P mat (castTarget hv (castSource hu e)) := by
  subst hu hv
  exact h

theorem kit_names_old {Yw : Word} (hold : ∀ a ∈ Yw, a.1 ∈ (𝕋).oldLetters) :
    ∀ a ∈ Yw, a.1 ∈ (routeKeyData X (routeTyping X)).names :=
  fun a ha => routeNames_old X (routeTyping X) _ (hold a ha)

theorem kit_map_name {Yw : Word} (hold : ∀ a ∈ Yw, a.1 ∈ (𝕋).oldLetters) :
    (Yw.map 𝐐.X.letterOf).map 𝐡 = Yw :=
  by
    erw [List.map_map]
    exact (List.map_congr_left fun a ha => RouteCoupons.nameLetterOf_lo
      (C := plusCore X (routeTyping X) (kitExtra X B V)) (routeNames_old X (routeTyping X) _ (hold a ha))).trans
      (List.map_id _)

/-- **The passage of the strand through a word on the leg `Aᵛ` is a plain crossing at the kit**: the crossing of the
dual colour wire with the word from its left. -/
theorem kit_strip_crossL (s : Bool) (Yw : Word) (hold : ∀ a ∈ Yw, a.1 ∈ (𝕋).oldLetters) :
    ∃ E : Expr 𝐐.R.signature ([𝐀𝐕] ++ Yw.map 𝐐.X.letterOf) (Yw.map 𝐐.X.letterOf ++ [𝐀𝐕]),
      PlainAt (𝐋).dim (𝐋).σ 𝐏 (plusRD X (routeTyping X) 𝐱).signatureMat E ∧
      ∀ m₁ m₂ q₁ q₂, Expr.value (𝐋).dim (plusRD X (routeTyping X) 𝐱).signatureMat E
          ((appendEquiv (𝐋).dim (Yw.map 𝐐.X.letterOf) [𝐀𝐕]).symm (m₁, m₂))
          ((appendEquiv (𝐋).dim [𝐀𝐕] (Yw.map 𝐐.X.letterOf)).symm (q₁, q₂)) =
        railPassBlock (𝐋).dim (𝕋).q ((𝕋).pass s) 𝐡 (Yw.map 𝐐.X.letterOf) m₁ m₂ q₁ q₂ := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp
    (crossWordL_isSome X (routeTyping X) 𝐱 s true false Yw (kit_names_old X hold))
  have hm := crossWordL_dual_mapRep X (routeTyping X) 𝐱 s Yw hold (kit_names_old X hold) he
  have hu : (colourAt X (routeTyping X) s true :: Yw).map (plusLo X (routeTyping X) 𝐱) =
      [𝐀𝐕] ++ Yw.map 𝐐.X.letterOf := by
    rw [kitCatalogue_colourLetter]; rfl
  have hv : (Yw ++ [colourAt X (routeTyping X) s true]).map (plusLo X (routeTyping X) 𝐱) =
      Yw.map 𝐐.X.letterOf ++ [𝐀𝐕] := by
    rw [kitCatalogue_colourLetter, List.map_append]; rfl
  refine ⟨castTarget hv (castSource hu e), plainAt_castTarget_castSource hu hv e (plainAt_crossWordL X (routeTyping X) 𝐱 s true Yw
    hold he), fun m₁ m₂ q₁ q₂ => ?_⟩
  have hK := mapRep_of_matC (Pd := 𝐐) (castTarget hv (castSource hu e))
    (F := fun o i => wordBlock (𝕋).q ((𝕋).pass s) Yw (o.getD Yw.length 0) (i.headD 0) (o.take Yw.length) i.tail)
    ((mapRep_castTarget _ _ _).mpr ((mapRep_castSource _ _ _).mpr hm))
  exact railPassBlock_of_mapRepL _ _ _ (kit_map_name X B V hold) _ hK m₁ m₂ q₁ q₂

/-- **The passage of the strand through a word on the leg `A` is a plain crossing at the kit**: the crossing of the
colour wire with the word from its right. -/
theorem kit_strip_crossR (s : Bool) (Yw : Word) (hold : ∀ a ∈ Yw, a.1 ∈ (𝕋).oldLetters) :
    ∃ E : Expr 𝐐.R.signature (Yw.map 𝐐.X.letterOf ++ [𝐀𝐚]) ([𝐀𝐚] ++ Yw.map 𝐐.X.letterOf),
      PlainAt (𝐋).dim (𝐋).σ 𝐏 (plusRD X (routeTyping X) 𝐱).signatureMat E ∧
      ∀ m₁ m₂ q₁ q₂, Expr.value (𝐋).dim (plusRD X (routeTyping X) 𝐱).signatureMat E
          ((appendEquiv (𝐋).dim [𝐀𝐚] (Yw.map 𝐐.X.letterOf)).symm (m₁, m₂))
          ((appendEquiv (𝐋).dim (Yw.map 𝐐.X.letterOf) [𝐀𝐚]).symm (q₁, q₂)) =
        railPassBlock (𝐋).dim (𝕋).q ((𝕋).pass s) 𝐡 (Yw.map 𝐐.X.letterOf) m₂ q₂ m₁ q₁ := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp
    (crossWordR_isSome X (routeTyping X) 𝐱 s false false Yw (kit_names_old X hold))
  have hm := crossWordR_mapRep X (routeTyping X) 𝐱 s Yw hold (kit_names_old X hold) he
  have hu : (Yw ++ [colourAt X (routeTyping X) s false]).map (plusLo X (routeTyping X) 𝐱) =
      Yw.map 𝐐.X.letterOf ++ [𝐀𝐚] := by
    rw [kitCatalogue_colourLetter, List.map_append]; rfl
  have hv : (colourAt X (routeTyping X) s false :: Yw).map (plusLo X (routeTyping X) 𝐱) =
      [𝐀𝐚] ++ Yw.map 𝐐.X.letterOf := by
    rw [kitCatalogue_colourLetter]; rfl
  refine ⟨castTarget hv (castSource hu e), plainAt_castTarget_castSource hu hv e (plainAt_crossWordR X (routeTyping X) 𝐱 s false Yw
    hold he), fun m₁ m₂ q₁ q₂ => ?_⟩
  have hK := mapRep_of_matC (Pd := 𝐐) (castTarget hv (castSource hu e))
    (F := fun o i => wordBlock (𝕋).q ((𝕋).pass s) Yw (i.getD Yw.length 0) (o.headD 0) o.tail (i.take Yw.length))
    ((mapRep_castTarget _ _ _).mpr ((mapRep_castSource _ _ _).mpr hm))
  exact railPassBlock_of_mapRepR _ _ _ (kit_map_name X B V hold) _ hK m₁ m₂ q₁ q₂

end KitBV

end SymPlGH.Paper.Section14Record
