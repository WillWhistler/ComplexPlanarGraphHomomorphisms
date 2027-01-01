module

public import SymPlGH.Paper.Section14RecordKitDetachedReadsCross
public import SymPlGH.Paper.Section14RecordKitDetachedReadsBend
public import SymPlGH.Paper.Section14RecordPlusValuePieces

/-!
# The crossings of the catalogue at the kit read as passages of the strand

At the matrix of the datum the crossing coupon of the catalogue (`PlusCatalogue.passV`), the colour wire of a side
passing a string `Y` of old letters from its right, is the passage `h^Y` of the strand (`passV_eqOn`), and the crossing
from its left (`crossRight1V`), the crossing at `Y^∨` bent round `Y`, is the passage at the index lists read in the
other direction (`crossRight1V_f`).

Section 14.10 ('The expansion of the closed diagram').
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)
local notation "𝒞" => plusCatalogue X B V

theorem plusCatalogue_colourLetter (s : Bool) : (𝒞).colourLetter s false = kitColour X s := rfl

/-- **The crossing coupon of the catalogue is the passage of the strand**, read in `ℂ`. -/
theorem passV_eqOn (s : Bool) (Y : Word) (hold : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) :
    NVal.EqOn (𝕋).alphabet.dim ((𝒞).passV s false Y)
      ⟨Y ++ [kitColour X s], kitColour X s :: Y, crossG X (routeTyping X) s Y⟩ := by
  have hname : ∀ a ∈ Y, a.1 ∈ (κR).names := fun a ha => routeNames_old X (routeTyping X) _ (hold a ha)
  have hA := kitColour_name X s
  have fA : ∀ a ∈ Y ++ [kitColour X s], a.1 ∈ (κR).names := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hname a ha
    · rw [List.mem_singleton.mp ha]; exact hA
  have fB : ∀ a ∈ kitColour X s :: Y, a.1 ∈ (κR).names := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hA
    · exact hname a ha
  have hs : ((plusDataKit X B V).X.table (plusCrossLabel X (routeTyping X)) (Y ++ [kitColour X s])
      (kitColour X s :: Y)).isSome := plusX_cross_some X (routeTyping X) (kitExtra X B V) s Y hold
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
  have hm : MapRep (plusDataAt X (routeTyping X) (kitExtra X B V)).R.letterDim
      (plusDataAt X (routeTyping X) (kitExtra X B V)).matC e (crossG X (routeTyping X) s Y) := by
    have h0 : plusTableT X (routeTyping X) (kitExtra X B V) (plusCrossLabel X (routeTyping X)) (Y ++ [kitColour X s])
        (kitColour X s :: Y) = some e := he
    rw [plusTableT, if_pos rfl] at h0
    cases h1 : crossTable X (routeTyping X) (kitExtra X B V) (Y ++ [kitColour X s]) (kitColour X s :: Y) with
    | some e1 =>
        rw [h1, Option.orElse_some] at h0
        cases h0
        exact crossTable_mapRep X (routeTyping X) (kitExtra X B V) s Y hold hname h1
    | none =>
        exfalso
        have := crossTable_isSome X (routeTyping X) (kitExtra X B V) s Y hold
        rw [h1] at this
        exact absurd this (by simp)
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  show (tableVal (P := plusDataKit X B V) (plusCrossLabel X (routeTyping X)) (Y ++ [kitColour X s])
    (kitColour X s :: Y)).f o i = _
  simp only [tableVal, he]
  exact datumFun_eq_of_mapRep (lo := plusLo X (routeTyping X) (kitExtra X B V)) (D := (𝕋).alphabet.dim) e rfl rfl
    (plus_fits X (routeTyping X) (kitExtra X B V) fA) (plus_fits X (routeTyping X) (kitExtra X B V) fB) hm o i ho hi

/-- The letters of the dual of a word of old letters are old letters. -/
theorem kitOld_dualWord {Y : Word} (hold : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) :
    ∀ a ∈ WordNode.dualWord Y, a.1 ∈ (𝕋).oldLetters := by
  intro a ha
  simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact hold b hb

/-- **The crossing of the colour wire with a string from its left is the passage of the strand**, at the output
`y ++ [v]` (the string, then the colour leaving at the right) and the input `[x] ++ z` (the colour entering at the
left, then the string): the block `h^Y_(v x)(y, z)` read in `ℂ`. -/
theorem crossRight1V_f (s : Bool) (Y : Word) (hold : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) {y z : List ℕ} {v x : ℕ}
    (vy : Valid (𝕋).alphabet.dim Y y) (vz : Valid (𝕋).alphabet.dim Y z) (hv : v < (𝕋).q) (hx : x < (𝕋).q) :
    ((𝒞).crossRight1V (𝕋).alphabet.dim s false Y).f (y ++ [v]) ([x] ++ z) =
      (routeLetters X).K.complexEmbedding (wordBlock (𝕋).q ((𝕋).pass s) Y v x y z) := by
  have hdA : (𝕋).alphabet.dim (kitColour X s).1 = (𝕋).q := (𝕋).dim_strand s
  have e := passV_eqOn X B V s (WordNode.dualWord Y) (kitOld_dualWord X hold)
  have hd : (WordNode.dualWord Y).length = Y.length := length_dualWord Y
  have ly := valid_length vy
  have lz := valid_length vz
  have E := NVal.EqOn.comp (NVal.EqOn.refl (d := (𝕋).alphabet.dim)
      (NVal.tensor (NVal.cupOf Y) (NVal.tensor (NVal.idOn [(𝒞).colourLetter s false]) (NVal.idOn Y))))
    (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl (NVal.idOn Y)) (NVal.EqOn.tensor e (NVal.EqOn.refl (NVal.idOn Y))))
      (NVal.EqOn.refl (NVal.tensor (NVal.idOn Y) (NVal.tensor (NVal.idOn [(𝒞).colourLetter s false]) (NVal.capOf Y))))
      (by simp [NVal.tensor, NVal.idOn, NVal.capOf, PlusCatalogue.passV, tableVal, plusCatalogue_colourLetter]))
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, PlusCatalogue.passV, tableVal, plusCatalogue_colourLetter])
  have vo : Valid (𝕋).alphabet.dim (Y ++ ([kitColour X s] ++ [])) (y ++ [v]) := by
    simpa using valid_append_iff.mpr ⟨y, [v], rfl, vy, List.Forall₂.cons (by rw [hdA]; exact hv) List.Forall₂.nil⟩
  have vi : Valid (𝕋).alphabet.dim ([] ++ ([kitColour X s] ++ Y)) ([x] ++ z) := by
    simpa using valid_append_iff.mpr ⟨[x], z, rfl, List.Forall₂.cons (by rw [hdA]; exact hx) List.Forall₂.nil, vz⟩
  refine (E.2.2 _ _ vo vi).trans ?_
  simp only [plusCatalogue_colourLetter]
  rw [bentRight_f (𝕋).alphabet.dim Y (kitColour X s) _ rfl rfl vy vz (by rw [hdA]; exact hv) (by rw [hdA]; exact hx)]
  unfold crossG
  have mate : ∀ a ∈ Y, ∀ j i b c, (𝕋).pass s (a.1, !a.2) j i b c = (𝕋).pass s a i j c b :=
    fun a ha => (𝕋).mate s a (hold a ha)
  have hg : (y.reverse ++ [x]).getD (WordNode.dualWord Y).length 0 = x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [ly, hd]), List.length_reverse, ly, hd,
      Nat.sub_self]; rfl
  have ht : (y.reverse ++ [x]).take (WordNode.dualWord Y).length = y.reverse := by
    rw [hd, ← ly, ← List.length_reverse, List.take_left]
  simp only [List.headD_cons, List.tail_cons, List.cons_append, List.nil_append, hg, ht]
  congr 1
  exact wordBlock_dualWord (𝕋).q ((𝕋).pass s) Y mate x v z y hx hv lz ly


/-- **The crossing of a branch of a tree read from the left of the colour**: the cup of `Y` on the right of the
colour, the colour passing `Y` from its left, and the subtree `cj` between the two halves of the cup, at the output
`u ++ (w ++ r)` and the colour `c` of the root: the sum over the colour `v` of the subtree of the block
`h^Y_(v c)(u, r.reverse)` times the subtree. -/
theorem crossShape_f (s : Bool) {Yw Ydw : Word} (hold : ∀ a ∈ Yw, a.1 ∈ (𝕋).oldLetters)
    (hYd : WordNode.dualWord Yw = Ydw) (cj : NVal) (hcs : cj.src = [kitColour X s]) {u w r : List ℕ} {c : ℕ}
    (vu : Valid (𝕋).alphabet.dim Yw u) (vw : Valid (𝕋).alphabet.dim cj.tgt w) (vr : Valid (𝕋).alphabet.dim Ydw r)
    (hc : c < (𝕋).q) :
    (NVal.comp (𝕋).alphabet.dim (NVal.tensor (NVal.idOn [(𝒞).colourLetter s false]) (NVal.cupOf Yw))
      (NVal.comp (𝕋).alphabet.dim (NVal.tensor ((𝒞).crossRightV (𝕋).alphabet.dim s false [Yw]) (NVal.idOn Ydw))
        (NVal.tensor (NVal.idOn Yw) (NVal.tensor cj (NVal.idOn Ydw))))).f (u ++ (w ++ r)) [c] =
      ∑ v : Fin (𝕋).q, (routeLetters X).K.complexEmbedding (wordBlock (𝕋).q ((𝕋).pass s) Yw v.val c u r.reverse) *
        cj.f w [v.val] := by
  have hdA : (𝕋).alphabet.dim (kitColour X s).1 = (𝕋).q := (𝕋).dim_strand s
  have hK := crossRightV_single (Cat := 𝒞) (dimE := (𝕋).alphabet.dim) s false Yw
  have E := NVal.EqOn.comp (NVal.EqOn.refl (d := (𝕋).alphabet.dim)
      (NVal.tensor (NVal.idOn [(𝒞).colourLetter s false]) (NVal.cupOf Yw)))
    (NVal.EqOn.comp (NVal.EqOn.tensor hK (NVal.EqOn.refl (NVal.idOn Ydw)))
      (NVal.EqOn.refl (NVal.tensor (NVal.idOn Yw) (NVal.tensor cj (NVal.idOn Ydw))))
      (by simp [NVal.tensor, NVal.idOn, crossRightV_tgt, hcs, plusCatalogue_colourLetter]))
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, crossRightV_src, hYd, plusCatalogue_colourLetter])
  have vo : Valid (𝕋).alphabet.dim (Yw ++ (cj.tgt ++ Ydw)) (u ++ (w ++ r)) :=
    valid_append_iff.mpr ⟨u, w ++ r, rfl, vu, valid_append_iff.mpr ⟨w, r, rfl, vw, vr⟩⟩
  have vi : Valid (𝕋).alphabet.dim ([kitColour X s] ++ []) [c] :=
    List.Forall₂.cons (by rw [hdA]; exact hc) List.Forall₂.nil
  refine (E.2.2 _ _ vo vi).trans ?_
  rw [stripShape_f' (𝕋).alphabet.dim Yw Ydw hYd ((𝒞).colourLetter s false) _ cj (crossRight1V_src s false Yw)
    (crossRight1V_tgt s false Yw) hcs vu vw vr (by rw [plusCatalogue_colourLetter, hdA]; exact hc)]
  have vrr : Valid (𝕋).alphabet.dim Yw r.reverse := by
    subst hYd
    have := valid_dualWord_reverse vr
    simpa [WordNode.dualWord, List.map_reverse, Function.comp_def] using this
  rw [plusCatalogue_colourLetter]
  simp only [sumOver, List.cons_append, List.nil_append]
  rw [Fin.sum_univ_eq_sum_range (fun v => ((𝒞).crossRight1V (𝕋).alphabet.dim s false Yw).f (u ++ [v]) (c :: r.reverse) *
      cj.f w [v]),
    Fin.sum_univ_eq_sum_range (fun v => (routeLetters X).K.complexEmbedding
      (wordBlock (𝕋).q ((𝕋).pass s) Yw v c u r.reverse) * cj.f w [v]), hdA]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [show c :: r.reverse = [c] ++ r.reverse from rfl,
    crossRight1V_f X B V s Yw hold vu vrr (Finset.mem_range.mp hv) hc]

/-- **The crossings from the right with a list of strings, the last first, are the passage of the strand through the
strings one after the other.** -/
theorem crossLeftRevV_f (s : Bool) : ∀ (Zs : List Word), (∀ a ∈ Zs.reverse.flatten, a.1 ∈ (𝕋).oldLetters) →
    ∀ {O u : List ℕ} {a b : ℕ}, Valid (𝕋).alphabet.dim Zs.reverse.flatten O →
      Valid (𝕋).alphabet.dim Zs.reverse.flatten u → a < (𝕋).q → b < (𝕋).q →
      ((𝒞).crossLeftRevV (𝕋).alphabet.dim s false Zs).f ([a] ++ O) (u ++ [b]) =
        (routeLetters X).K.complexEmbedding (wordBlock (𝕋).q ((𝕋).pass s) Zs.reverse.flatten b a O u)
  | [], _, O, u, a, b, vO, vu, ha, hb => by
      have hO : O = [] := List.forall₂_nil_left_iff.mp vO
      have hu : u = [] := List.forall₂_nil_left_iff.mp vu
      subst hO hu
      simp only [PlusCatalogue.crossLeftRevV, NVal.idOn, List.reverse_nil, List.flatten_nil, List.append_nil,
        List.nil_append, wordBlock]
      by_cases h : a = b
      · subst h; simp
      · have h' : ¬ b = a := fun e => h e.symm
        simp [h, h']
  | Y :: rest, hold, O, u, a, b, vO, vu, ha, hb => by
      have hW : (Y :: rest).reverse.flatten = rest.reverse.flatten ++ Y := by simp
      rw [hW] at vO vu hold ⊢
      obtain ⟨OR, OY, rfl, vOR, vOY⟩ := valid_append_iff.mp vO
      obtain ⟨uR, uY, rfl, vuR, vuY⟩ := valid_append_iff.mp vu
      have hR : ∀ a ∈ rest.reverse.flatten, a.1 ∈ (𝕋).oldLetters := fun a h => hold a (List.mem_append_left _ h)
      have hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters := fun a h => hold a (List.mem_append_right _ h)
      have hdA : (𝕋).alphabet.dim (kitColour X s).1 = (𝕋).q := (𝕋).dim_strand s
      have lOR := valid_length vOR
      have luR := valid_length vuR
      have lOY := valid_length vOY
      have luY := valid_length vuY
      have E := NVal.EqOn.comp (NVal.EqOn.tensor (idPortsV_eqOn (d := (𝕋).alphabet.dim) rest.reverse)
          (passV_eqOn X B V s Y hY))
        (NVal.EqOn.refl ((NVal.tensor ((𝒞).crossLeftRevV (𝕋).alphabet.dim s false rest) (NVal.idOn Y))))
        (by simp [NVal.tensor, NVal.idOn, idPortsV_tgt, crossLeftRevV_src, PlusCatalogue.crossLeft1V,
          PlusCatalogue.passV, tableVal, plusCatalogue_colourLetter])
      have vo : Valid (𝕋).alphabet.dim (((𝒞).crossLeftRevV (𝕋).alphabet.dim s false rest).tgt ++ Y)
          ([a] ++ (OR ++ OY)) := by
        rw [crossLeftRevV_tgt, plusCatalogue_colourLetter, List.cons_append]
        exact List.Forall₂.cons (by rw [hdA]; exact ha) (valid_append_iff.mpr ⟨OR, OY, rfl, vOR, vOY⟩)
      have vi : Valid (𝕋).alphabet.dim ((idPortsV rest.reverse).src ++ ((𝒞).crossLeft1V s false Y).src)
          (uR ++ uY ++ [b]) := by
        rw [idPortsV_src]
        show Valid _ (rest.reverse.flatten ++ (Y ++ [(𝒞).colourLetter s false])) _
        rw [List.append_assoc, plusCatalogue_colourLetter]
        exact valid_append_iff.mpr ⟨uR, uY ++ [b], rfl, vuR,
          valid_append_iff.mpr ⟨uY, [b], rfl, vuY, List.Forall₂.cons (by rw [hdA]; exact hb) List.Forall₂.nil⟩⟩
      refine (E.2.2 _ _ vo vi).trans ?_
      rw [NVal.comp_f_plus (𝕋).alphabet.dim (by simp [NVal.tensor, NVal.idOn, crossLeftRevV_src,
        plusCatalogue_colourLetter])]
      show sumOver (𝕋).alphabet.dim (rest.reverse.flatten ++ (kitColour X s :: Y)) _ = _
      rw [sumOver_app]
      have ih := fun k (hk : k < (𝕋).q) => crossLeftRevV_f s rest (by simpa using hR) (O := OR) (u := uR) (a := a)
        (b := k) (by simpa using vOR) (by simpa using vuR) ha hk
      have pw : ∀ mR k mY, Valid (𝕋).alphabet.dim rest.reverse.flatten mR → mY.length = Y.length →
          (NVal.tensor ((𝒞).crossLeftRevV (𝕋).alphabet.dim s false rest) (NVal.idOn Y)).f ([a] ++ (OR ++ OY))
              (mR ++ (k :: mY)) *
            (NVal.tensor (NVal.idOn (rest.reverse).flatten)
              (⟨Y ++ [kitColour X s], kitColour X s :: Y, crossG X (routeTyping X) s Y⟩ : NVal)).f
              (mR ++ (k :: mY)) (uR ++ uY ++ [b]) =
          (if uR = mR then 1 else 0) * ((if OY = mY then 1 else 0) *
            (((𝒞).crossLeftRevV (𝕋).alphabet.dim s false rest).f ([a] ++ OR) (mR ++ [k]) *
              crossG X (routeTyping X) s Y (k :: mY) (uY ++ [b]))) := by
        intro mR k mY vmR lmY
        have lmR := valid_length vmR
        simp only [NVal.tensor, NVal.idOn, crossLeftRevV_tgt, crossLeftRevV_src, List.length_cons,
          List.length_append, List.length_singleton, plusCatalogue_colourLetter]
        have e1 : [a] ++ (OR ++ OY) = ([a] ++ OR) ++ OY := by simp
        have e2 : mR ++ k :: mY = (mR ++ [k]) ++ mY := by simp
        have e3 : uR ++ uY ++ [b] = uR ++ (uY ++ [b]) := by simp
        have l2 : (mR ++ [k]).length = (rest.reverse.flatten).length + 1 := by simp [lmR]
        simp only [List.length_nil, Nat.zero_add]
        rw [e1, e2, e3, List.take_left' l2, List.drop_left' l2,
          List.take_left' luR, List.drop_left' luR, List.append_assoc mR [k] mY, List.take_left' lmR,
          List.drop_left' lmR]
        simp only [List.cons_append, List.nil_append, List.singleton_append]
        have hOR' : OR.length = (List.map List.length rest).sum := by rw [lOR]; simp
        by_cases h1 : uR = mR <;> by_cases h2 : OY = mY <;>
          simp [h1, h2, eq_comm, ← hOR', List.take_left, List.drop_left] <;> ring
      rw [sumOver_congr (𝕋).alphabet.dim _ fun mR vmR => by
        simp only [sumOver]
        exact Finset.sum_congr rfl fun k _ => sumOver_congr (𝕋).alphabet.dim Y fun mY vmY =>
          pw mR k.val mY vmR (valid_length vmY)]
      simp only [sumOver_mul_left, sumOver_delta_l (𝕋).alphabet.dim Y OY vOY]
      rw [sumOver_congr (𝕋).alphabet.dim _ fun mR vmR => by
        rw [← Finset.mul_sum]]
      rw [sumOver_delta_l (𝕋).alphabet.dim _ uR vuR]
      rw [wordBlock_append (𝕋).q ((𝕋).pass s) Y b OY uY rest.reverse.flatten a OR uR ha lOR luR, map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun k => ((𝒞).crossLeftRevV (𝕋).alphabet.dim s false rest).f ([a] ++ OR)
          (uR ++ [k]) * crossG X (routeTyping X) s Y (k :: OY) (uY ++ [b])),
        Fin.sum_univ_eq_sum_range (fun k => (routeLetters X).K.complexEmbedding
          (wordBlock (𝕋).q ((𝕋).pass s) rest.reverse.flatten k a OR uR *
            wordBlock (𝕋).q ((𝕋).pass s) Y b k OY uY)), hdA]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ih k (Finset.mem_range.mp hk), map_mul]
      congr 1
      unfold crossG
      have hgd : (uY ++ [b]).getD Y.length 0 = b := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), luY, Nat.sub_self]; rfl
      have htk : (uY ++ [b]).take Y.length = uY := by rw [← luY, List.take_left]
      simp only [List.headD_cons, List.tail_cons, hgd, htk]

end SymPlGH.Paper.Section14Record
