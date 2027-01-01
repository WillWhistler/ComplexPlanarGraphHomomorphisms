module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotEdges
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopInner
public import SymPlGH.Paper.Section14PlusDiscFamilyRotTop
public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapOut
public import SymPlGH.Paper.Section14RecordPlusEvalSitesAlign
public import SymPlGH.Paper.Section14RecordPlusRunsSimRotMap
public import SymPlGH.Paper.Section14PlusDiscFamilyWireChiEnds

/-!
# The top label of a rotation with seams

All the variables inserted on the path to the child precede the variables of
the child. Only occurrences in this prefix need label one. The same argument
tracks the right lift and the child's position, including a suffix of wraps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

set_option quotPrecheck false
set_option hygiene false

section Labels

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {n d : ℕ} (code : RT.Perms ↪ Fin d)

/-- Only the occurrences among the first m variables read the unit label.
Reader variables and the variables of the child are unrestricted. -/
def RotTopLabels (ks : List (Option (Fin n))) (y : List (Fin d)) (v m : ℕ) : Prop :=
  ∀ j < m, ks[j]? = some none → (y[v+j]?.bind (Expr.decodePerm code)).getD 1 = 1

variable {code} {y : List (Fin d)} {v : ℕ}

theorem RotTopLabels.split {a b : List (Option (Fin n))} {m : ℕ}
    (h : RotTopLabels code (a ++ b) y v (a.length + m)) :
    RotTopLabels code a y v a.length ∧ RotTopLabels code b y (v + a.length) m := by
  constructor
  · intro j hj hk
    exact h j (by omega) (by rwa [List.getElem?_append_left hj])
  · intro j hj hk
    rw [Nat.add_assoc]
    exact h (a.length + j) (by omega) (by
      rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left])

theorem RotTopLabels.labelsOne {f : CExpr R₀.signature}
    (h : RotTopLabels code f.varKinds y v (nVars f)) :
    LabelsOne code f ((y.drop v).take (nVars f)) := by
  induction f generalizing v with
  | occ k =>
    have h0 := h 0 (by simp [nVars, CExpr.varKinds]) rfl
    rw [LabelsOne, List.head?_eq_getElem?, List.getElem?_take, ite_eq_left (by simp [nVars, CExpr.varKinds]),
      List.getElem?_drop]
    exact h0
  | comp f g ihf ihg | tensor f g ihf ihg =>
    simp only [nVars, CExpr.varKinds, List.length_append] at h
    obtain ⟨h1,h2⟩ := h.split
    simp only [LabelsOne, nVars, CExpr.varKinds, List.length_append, List.take_take,
      Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
    exact ⟨ihf h1, ihg h2⟩
  | _ => trivial

end Labels

section Link

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H] {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr P.R.signature → H)

local notation "𝐭" => rotTop code act inProgram outP

/-- The path to J through a rotation, with the output permutation of the
identities on the right. The variable segment of J is a suffix. -/
structure RotTopLink (F J : CExpr P.R.signature) (p : List Step) (u : H) : Prop where
  sub : compressedSub F p = some J
  vars : ∃ a, F.varKinds = a ++ J.varKinds
  base : ∀ v, wireBaseV F p v = v + (nVars F - nVars J)
  pos : ∀ {ρ c o i v l}, PosAtL outP ρ c F o i v l →
    ∃ i', PosAtL outP ρ c J (compressedBase F p o) i' (v + (nVars F - nVars J)) (permLift u l)
  top : ∀ {y v l}, RotTopLabels code F.varKinds y v (nVars F - nVars J) →
    𝐭 F y v l = 𝐭 J y (v + (nVars F - nVars J)) (permLift u l)

variable {code act inProgram outP} {F G J : CExpr P.R.signature} {p q : List Step} {u w : H}
local notation "𝐋" => RotTopLink code act inProgram outP

theorem RotTopLink.refl (F : CExpr P.R.signature) : 𝐋 F F [] 1 where
  sub := by simp [compressedSub]
  vars := ⟨[], rfl⟩
  base _ := by simp [wireBaseV]
  pos hp := by simp only [compressedBase, Nat.sub_self, Nat.add_zero, permLift, inv_one, one_mul]; exact ⟨_, hp⟩
  top _ := by simp [permLift]

theorem RotTopLink.trans (h : 𝐋 F G p u) (h' : 𝐋 G J q w) : 𝐋 F J (p ++ q) (u*w) := by
  obtain ⟨a,ha⟩ := h.vars
  obtain ⟨b,hb⟩ := h'.vars
  have h1 : nVars F - nVars G = a.length := by simp [nVars, ha]
  have h2 : nVars G - nVars J = b.length := by simp [nVars, hb]
  have h3 : nVars F - nVars J = a.length + b.length := by simp [nVars, ha, hb, ← Nat.add_assoc]
  refine ⟨(compressedSub_append (P := P) q h.sub).trans h'.sub, ⟨a ++ b, by rw [ha, hb, List.append_assoc]⟩, ?_, ?_, ?_⟩
  · intro v
    rw [wireBaseV_append q h.sub, h.base, h'.base, h1, h2, h3, Nat.add_assoc]
  · intro ρ c o i v l hp
    obtain ⟨i₁,hp₁⟩ := h.pos hp
    obtain ⟨i₂,hp₂⟩ := h'.pos hp₁
    rw [compressedBase_append_at q h.sub, h3, ← Nat.add_assoc, ← permLift_mul, ← h1, ← h2]
    exact ⟨i₂,hp₂⟩
  · intro y v l hlabel
    rw [ha, h3] at hlabel
    obtain ⟨hla,hlb⟩ := hlabel.split
    have h0 : RotTopLabels code F.varKinds y v (nVars F - nVars G) := by
      rw [ha, h1]
      intro j hj hk
      rw [List.getElem?_append_left hj] at hk
      exact hla j hj hk
    rw [h.top h0, h1, h'.top (by rw [h2]; exact hlb), h2, h3, Nat.add_assoc, permLift_mul]


theorem RotTopLink.top_wire (h : 𝐋 F J p u) {y : List (Fin d)} {v : ℕ} {l : H}
    (hl : RotTopLabels code F.varKinds y v (nVars F - nVars J)) :
    𝐭 F y v l = 𝐭 J y (wireBaseV F p v) (permLift u l) := by
  rw [h.base, h.top hl]

theorem RotTopLink.le (h : 𝐋 F J p u) : nVars J ≤ nVars F := by
  obtain ⟨a,ha⟩ := h.vars
  simp [nVars, ha]

end Link

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
  (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed ws)
  (oR oL : Option (RotSide P))

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐒" => Option (RotSide P) × Option (RotSide P)
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐫" => rotTop code act 𝐢 𝐨
local notation "𝐋" => RotTopLink code act 𝐢 𝐨
local notation "𝐰" w:arg => wordPerm T.σ (List.map P.X.letterOf w)

include hact

theorem rotTops_local (p : Word) (e : Term Letter (Section14Composite.Piece P)) (Δ : 𝔻) :
    𝐋 (𝐅 (.local p (some e) (.disc Δ .nil))) (𝐅 Δ) [.compR, .tens_l] 1 := by
  let A := flatten Cat ws e
  let B := 𝐅 Δ
  change 𝐋 (.comp A (.tensor B (𝐈 []))) B _ _
  have hv : nVars (.comp A (.tensor B (𝐈 []))) - nVars B = nVars A := by
    simp [nVars, CExpr.varKinds]
  refine ⟨by simp [compressedSub], ⟨A.varKinds, by simp [CExpr.varKinds]⟩, ?_, ?_, ?_⟩
  · intro v
    simp only [wireBaseV, hv]
  · intro ρ c o i v l hp
    have h := hp.compR.tens_l
    rw [rotOut_empty T P.X Cat ws] at h
    simp only [hv, compressedBase]
    exact ⟨_, h⟩
  · intro y v l hy
    rw [hv] at hy ⊢
    have hl : RotTopLabels code A.varKinds y v (nVars A) := by
      intro j hj h
      exact hy j hj (by rw [CExpr.varKinds, List.getElem?_append_left hj]; exact h)
    rw [rotTop_seam hact hl.labelsOne (occless_idPorts Cat ws _).occFree (rotOut_empty T P.X Cat ws)]
    simp [permLift]

theorem rotTops_incl (Δ : 𝔻) :
    𝐋 (𝐅 (inclR oR oL (inclL Cat oR oL Δ))) (𝐅 Δ) (inclPre oR ++ inclPre oL) 1 := by
  cases oR <;> cases oL <;> simp only [inclR, inclL]
  · exact .refl _
  · exact rotTops_local Cat ws T code act hact _ _ _
  · exact rotTops_local Cat ws T code act hact _ _ _
  · rw [← one_mul (1 : H)]
    exact (rotTops_local Cat ws T code act hact _ _ _).trans (rotTops_local Cat ws T code act hact _ _ _)

theorem rotTops_adj (Δ : 𝔻) :
    𝐋 (𝐅 (adjL Cat oR oL (adjR Cat oR oL Δ))) (𝐅 Δ) (inclPre oL ++ inclPre oR) 1 := by
  cases oL <;> cases oR <;> simp only [adjL, adjR]
  · exact .refl _
  · exact rotTops_local Cat ws T code act hact _ _ _
  · exact rotTops_local Cat ws T code act hact _ _ _
  · rw [← one_mul (1 : H)]
    exact (rotTops_local Cat ws T code act hact _ _ _).trans (rotTops_local Cat ws T code act hact _ _ _)

theorem rotTops_seam (s : 𝐒) (Δ : 𝔻) :
    𝐋 (𝐅 (seamDisc Cat oR oL s Δ)) (𝐅 Δ) (seamPre s) 1 := by
  obtain ⟨sR,sL⟩ := s
  cases sL <;> cases sR <;> simp only [seamDisc, adjL, inclL, seamAdjR, seamInclR]
  · exact .refl _
  · rw [← one_mul (1 : H)]
    exact (rotTops_local Cat ws T code act hact _ _ _).trans (rotTops_local Cat ws T code act hact _ _ _)
  · rw [← one_mul (1 : H)]
    exact (rotTops_local Cat ws T code act hact _ _ _).trans (rotTops_local Cat ws T code act hact _ _ _)
  · rw [← one_mul (1 : H), ← one_mul (1 : H)]
    exact ((rotTops_local Cat ws T code act hact _ _ _).trans (rotTops_local Cat ws T code act hact _ _ _)).trans
      ((rotTops_local Cat ws T code act hact _ _ _).trans (rotTops_local Cat ws T code act hact _ _ _))

include hone hσ hW

theorem rotTops_wrap (q : ℕ × Bool) (Δ : 𝔻) :
    𝐋 (𝐅 (rotWrap Cat ws oR oL q Δ)) (𝐅 Δ)
      [.compR, .compR, .tens_r, .tens_l] ((𝐰 (Cat.pws ws [q]))⁻¹) := by
  let W := Cat.pws ws [q]
  let Z := dualStr (𝐊) W
  let A := CExpr.tensor (𝐈 (rotSideColours Cat oR ++ rotSideColours Cat oL))
    (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws W))
  let B := CExpr.tensor (flatten Cat ws (rotChi Cat ws oR oL q)) (𝐈 Z)
  let Q := 𝐈 W
  let D := 𝐈 Z
  let J := 𝐅 Δ
  change 𝐋 (.comp A (.comp B (.tensor Q (.tensor J D)))) J _ _
  have hw : Cat.Listed W := by
    simpa only [W, PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      PlusCatalogue.Listed] using PlusCatalogue.portWordAt_listed hW q
  have hD : 𝐨 D = (𝐰 W)⁻¹ := rotOut_D T P.X hσ hw
  have hV : D.varKinds = [] := varKinds_idPorts _ _ _
  have hv : nVars (.comp A (.comp B (.tensor Q (.tensor J D)))) - nVars J =
      nVars A + nVars B + nVars Q := by
    simp [nVars, CExpr.varKinds, hV, ← Nat.add_assoc]
  refine ⟨by simp [compressedSub],
    ⟨A.varKinds ++ B.varKinds ++ Q.varKinds, by simp [CExpr.varKinds, hV, List.append_assoc]⟩, ?_, ?_, ?_⟩
  · intro v
    simp only [wireBaseV, hv, ← Nat.add_assoc]
  · intro ρ c o i v l hp
    have h := hp.compR.compR.tens_r.tens_l
    rw [hD] at h
    simp only [hv, compressedBase, ← Nat.add_assoc]
    exact ⟨_, h⟩
  · intro y v l _
    have hA : OccFree A = true := by
      simp only [A, OccFree, (occless_idPorts Cat ws _).occFree, (occless_cupPorts Cat ws _).occFree,
        Bool.and_self]
    have hB : OccFree B = true := by
      simp only [B, OccFree, (rotChi_wireEnds hW q oR oL 0).1, (occless_idPorts Cat ws _).occFree, Bool.and_self]
    have hQ : OccFree Q = true := (occless_idPorts Cat ws _).occFree
    have hD0 : OccFree D = true := (occless_idPorts Cat ws _).occFree
    have hio : 𝐢 Q = 𝐨 Q := rotArm_idPorts_eq Cat ws T _
    rw [rotTop_wrap hact hone hA hB hQ hD0 hio, hD, hv, ← Nat.add_assoc, ← Nat.add_assoc]

theorem rotTops_wraps (ss : List (𝐒)) (D : List (ℕ × Bool)) (Δ : 𝔻) :
    𝐋 (𝐅 (rotWraps' Cat ws oR oL ss D Δ)) (𝐅 Δ) (seamInnerSteps ss D.length) ((𝐰 (Cat.pws ws D))⁻¹) := by
  induction D generalizing ss with
  | nil =>
    change 𝐋 (𝐅 Δ) (𝐅 Δ) [] ((1 : H)⁻¹)
    rw [inv_one]
    exact .refl _
  | cons q qs ih =>
    cases qs with
    | nil => exact rotTops_wrap Cat ws T code act hact hone hσ hW oR oL q Δ
    | cons r rs =>
      let E := rotWraps' Cat ws oR oL ss.tail (r :: rs) Δ
      let S := ss.headD (none,none)
      have h := ((rotTops_wrap Cat ws T code act hact hone hσ hW oR oL q (seamDisc Cat oR oL S E)).trans
        (rotTops_seam Cat ws T code act hact oR oL S E)).trans (ih ss.tail)
      have hw : Cat.pws ws (q :: r :: rs) = Cat.pws ws [q] ++ Cat.pws ws (r :: rs) := by
        simp [PlusCatalogue.pws]
      rw [rotWraps', hw, List.map_append, wordPerm_append, mul_inv_rev]
      simpa only [List.length_cons, seamInnerSteps, mul_one] using h

theorem rotTops_mid (ss : List (𝐒)) (D : List (ℕ × Bool)) (dJ : 𝔻) :
    𝐋 (𝐅 (rotMidDisc Cat ws oR oL ss D dJ)) (𝐅 dJ) (rotMidPath oR oL ss D) ((𝐰 (Cat.pws ws D))⁻¹) := by
  have h := ((rotTops_incl Cat ws T code act hact oR oL _).trans
    (rotTops_wraps Cat ws T code act hact hone hσ hW oR oL ss D (adjL Cat oR oL (adjR Cat oR oL dJ)))).trans
    (rotTops_adj Cat ws T code act hact oR oL dJ)
  simpa only [rotMidPath, rotMidDisc, List.append_assoc, one_mul, mul_one] using h

section Pair

omit hσ hW in
/-- The final pairing has no variables and leaves the lift unchanged. -/
theorem rotTops_pair (F : CExpr P.R.signature) (Y Z : Word)
    (hp : 𝐨 F = 𝐨 (.tensor (𝐈 []) (.tensor (Cat.capPorts ws (Section14Composite.leafPorts Cat ws Y)) (𝐈 Z)))) :
    𝐋 (.comp F (.tensor (𝐈 []) (.tensor (Cat.capPorts ws (Section14Composite.leafPorts Cat ws Y)) (𝐈 Z))))
      F [.compL] 1 := by
  let R := CExpr.tensor (𝐈 []) (.tensor (Cat.capPorts ws (Section14Composite.leafPorts Cat ws Y)) (𝐈 Z))
  have hv : nVars (.comp F R) - nVars F = 0 := by simp [R, nVars, CExpr.varKinds]
  have hR : Occless R := ⟨occless_idPorts Cat ws _, occless_capPorts Cat ws _, occless_idPorts Cat ws _⟩
  change 𝐋 (.comp F R) _ _ _
  refine ⟨by simp [compressedSub], ⟨[], by simp [R, CExpr.varKinds]⟩, ?_, ?_, ?_⟩
  · intro v
    simp [wireBaseV, hv]
  · intro ρ c o i v l h
    simp only [compressedBase, hv, Nat.add_zero, permLift, inv_one, one_mul]
    exact ⟨_, h.compL⟩
  · intro y v l _
    rw [rotTop_post hact hone hR.occFree hp, hv]
    simp [permLift]

omit hact hone hσ hW in
private theorem rotTops_cap : ∀ ps : List (ℕ × Bool), 𝐨 (Cat.capPorts ws ps) = 1
  | [] => rotOut_empty T P.X Cat ws
  | [_] => rfl
  | _ :: q :: ps => rotTops_cap (q :: ps)

omit hact hone hσ in
private theorem rotTops_listed (ps : List (ℕ × Bool)) : Cat.Listed (Cat.pws ws ps) := by
  intro a ha
  simp only [PlusCatalogue.pws, List.mem_flatMap] at ha
  obtain ⟨p, -, hp⟩ := ha
  exact PlusCatalogue.portWordAt_listed hW p a hp

variable (ss : List (𝐒)) (c₁ c₂ : List Item) (dJ : 𝔻)
local notation "𝐘" => Cat.pws ws (Cat.ports ws c₁)
local notation "𝐙" => Cat.pws ws (Cat.ports ws c₂)
local notation "𝐐" => rotPorts Cat ws c₁
local notation "𝐏" => Cat.idPorts ws (Cat.ports ws c₁)
local notation "𝐌" => 𝐅 (rotMidDisc Cat ws oR oL ss (𝐐) dJ)
local notation "𝐉" => 𝐅 dJ
local notation "𝐑" => 𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)
local notation "𝐀" => CExpr.tensor (𝐈 []) (.tensor (Cat.capPorts ws (Section14Composite.leafPorts Cat ws (𝐘)))
  (𝐈 ((𝐙) ++ (𝐘))))

omit hact hone in
theorem rotTops_pair_out (hJ : 𝐨 (𝐉) = 𝐰 ((𝐘) ++ (𝐙))) :
    𝐨 (𝐌) = 𝐨 (𝐀) := by
  have hI (B : 𝔻) : 𝐨 (𝐅 (inclR oR oL (inclL Cat oR oL B))) = 𝐨 (𝐅 B) := by
    cases oR <;> cases oL <;> simp only [inclR, inclL, rotOut_local T P.X Cat ws]
  have hZY : Cat.Listed ((𝐙) ++ (𝐘)) :=
    PlusCatalogue.listed_append.mpr ⟨rotTops_listed Cat ws hW _, rotTops_listed Cat ws hW _⟩
  rw [rotMidDisc, hI, rotOut_wraps T P.X hσ _ _ _ hW, rotOut_adj T P.X Cat ws, hJ,
    rot_pws_rotPorts, pws_dualPorts, rotOut_dual T P.X hσ, outPC_tensor, outPC_tensor,
    rotOut_empty T P.X Cat ws, rotTops_cap Cat ws T, rotOut_id T P.X hZY]
  simp only [List.map_append, wordPerm_append, inv_inv, mul_one, mul_assoc, mul_inv_cancel]

/-- The whole disc, using the target word of the child to match the final pairing. -/
theorem rotTops_full (hJ : 𝐨 (𝐉) = 𝐰 ((𝐘) ++ (𝐙))) :
    𝐋 (𝐑) (𝐉) (.compL :: rotMidPath oR oL ss (𝐐)) (𝐨 (𝐏)) := by
  have h := (rotTops_pair Cat ws T code act hact hone (𝐌) (𝐘) ((𝐙) ++ (𝐘))
    (rotTops_pair_out Cat ws T hσ hW oR oL ss c₁ c₂ dJ hJ)).trans
    (rotTops_mid Cat ws T code act hact hone hσ hW oR oL ss (𝐐) dJ)
  rw [one_mul, rot_pws_rotPorts, pws_dualPorts, rotOut_dual T P.X hσ, inv_inv] at h
  rw [outPC, (rot_idPorts_letters Cat ws _).2]
  exact h

end Pair


section Arm

/-- Only the wraps preceding a given port, including their final seams. -/
theorem rotTops_pre (ss : List (𝐒)) (pre : List (ℕ × Bool))
    (q : ℕ × Bool) (suf : List (ℕ × Bool)) (Δ : 𝔻) :
    𝐋 (𝐅 (rotWraps' Cat ws oR oL ss (pre ++ q :: suf) Δ))
      (𝐅 (rotWrap Cat ws oR oL q (rotEdgeTail Cat ws oR oL (ss.drop pre.length) suf Δ)))
      (seamWrapSteps ss pre.length) ((𝐰 (Cat.pws ws pre))⁻¹) := by
  induction pre generalizing ss with
  | nil =>
    rw [show 𝐰 (Cat.pws ws []) = 1 from rfl, inv_one]
    cases suf <;> exact .refl _
  | cons a pre ih =>
    have he : rotWraps' Cat ws oR oL ss (a :: pre ++ q :: suf) Δ =
        rotWrap Cat ws oR oL a (seamDisc Cat oR oL (ss.headD (none, none))
          (rotWraps' Cat ws oR oL ss.tail (pre ++ q :: suf) Δ)) := by
      cases pre <;> rfl
    let E := rotWraps' Cat ws oR oL ss.tail (pre ++ q :: suf) Δ
    let S := ss.headD (none,none)
    have h := ((rotTops_wrap Cat ws T code act hact hone hσ hW oR oL a (seamDisc Cat oR oL S E)).trans
      (rotTops_seam Cat ws T code act hact oR oL S E)).trans (ih ss.tail)
    have hw : Cat.pws ws (a :: pre) = Cat.pws ws [a] ++ Cat.pws ws pre := by simp [PlusCatalogue.pws]
    have hd : ss.drop (pre.length + 1) = ss.tail.drop pre.length := by cases ss <;> simp
    rw [he, hw, List.map_append, wordPerm_append, mul_inv_rev, List.length_cons, hd, seamWrapSteps]
    simpa only [mul_one] using h

variable (ss : List (𝐒)) (dJ : 𝔻) (c₁ : List Item) {pre suf : List (ℕ × Bool)} {q : ℕ × Bool}
local notation "𝐐" => rotPorts Cat ws c₁
local notation "𝐏" => Cat.idPorts ws (Cat.ports ws c₁)
local notation "𝐌" => 𝐅 (rotMidDisc Cat ws oR oL ss (𝐐) dJ)
local notation "𝐉" => 𝐅 dJ
local notation "𝐄" => rotEdgeInside Cat ws oR oL ss pre suf dJ
local notation "𝐁" => 𝐅 (𝐄)
local notation "𝐑" => 𝐅 (rotWrap Cat ws oR oL q (𝐄))
local notation "𝐕" => wireBaseV (𝐌) (rotEdgePath oR oL ss pre)
local notation "𝐮" => 𝐰 (Cat.pws ws pre)

theorem rotTops_edge (hs : (𝐐) = pre ++ q :: suf) :
    𝐋 (𝐌) (𝐑) (rotEdgePath oR oL ss pre) ((𝐮)⁻¹) := by
  rw [hs]
  have h := (rotTops_incl Cat ws T code act hact oR oL _).trans
    (rotTops_pre Cat ws T code act hact hone hσ hW oR oL ss pre q suf (adjL Cat oR oL (adjR Cat oR oL dJ)))
  rw [one_mul] at h
  exact h

theorem rotTops_mid_child :
    𝐋 (𝐌) (𝐉) (rotMidPath oR oL ss (𝐐)) (𝐨 (𝐏)) := by
  have h := rotTops_mid Cat ws T code act hact hone hσ hW oR oL ss (𝐐) dJ
  rw [rot_pws_rotPorts, pws_dualPorts, rotOut_dual T P.X hσ, inv_inv] at h
  rw [outPC, (rot_idPorts_letters Cat ws _).2]
  exact h

local notation "𝐘" => Cat.pws ws [q]
local notation "𝐚" => 𝐈 (𝐘)
local notation "𝐝" => 𝐈 (dualStr (𝐊) (𝐘))
local notation "𝐜" => CExpr.tensor (𝐈 (rotSideColours Cat oR ++ rotSideColours Cat oL))
    (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (𝐘)))
local notation "𝐢₁" => CExpr.tensor (flatten Cat ws (rotChi Cat ws oR oL q)) (𝐝)
local notation "𝐐₀" => Cat.idPorts ws (dualPorts (Cat.ports ws c₁))

/-- The top hypothesis of the arm move at each port, with the same child top
and the same prefix condition for all ports. -/
theorem rotTops_arm {yT yD : List (Fin d)} {vT vD : ℕ} {l : H} {J : CExpr P.R.signature}
    (hs : (𝐐) = pre ++ q :: suf)
    (hl : RotTopLabels code (𝐌).varKinds yD vD (nVars (𝐌) - nVars (𝐉)))
    (ht : 𝐫 J yT (vT + nVars (𝐐₀)) (permLift (𝐨 (𝐏)) l) =
      𝐫 (𝐉) yD (wireBaseV (𝐌) (rotMidPath oR oL ss (𝐐)) vD) (permLift (𝐨 (𝐏)) l)) :
    𝐫 J yT (vT + nVars (𝐐₀)) (permLift (𝐨 (𝐏)) l) =
      𝐫 (𝐁) yD ((𝐕 vD) + nVars (𝐜) + nVars (𝐢₁) + nVars (𝐚))
        (permLift (𝐨 (𝐝)) (permLift ((𝐮)⁻¹) l)) := by
  have hm := rotTops_mid_child Cat ws T code act hact hone hσ hW oR oL ss dJ c₁
  have he := rotTops_edge Cat ws T code act hact hone hσ hW oR oL ss dJ c₁ hs
  have hw := rotTops_wrap Cat ws T code act hact hone hσ hW oR oL q (𝐄)
  have hj : nVars (𝐉) ≤ nVars (𝐁) := by
    have ha := rotTops_adj Cat ws T code act hact oR oL dJ
    cases suf with
    | nil => exact ha.le
    | cons a as =>
      let E := adjL Cat oR oL (adjR Cat oR oL dJ)
      let S := ss.drop pre.length
      have h0 := rotTops_wraps Cat ws T code act hact hone hσ hW oR oL S.tail (a :: as) E
      have h1 := rotTops_seam Cat ws T code act hact oR oL (S.headD (none,none))
        (rotWraps' Cat ws oR oL S.tail (a :: as) E)
      exact ((h1.trans h0).trans ha).le
  have hp := he.trans hw
  have hl' : RotTopLabels code (𝐌).varKinds yD vD (nVars (𝐌) - nVars (𝐁)) :=
    fun j hj' => hl j (lt_of_lt_of_le hj' (Nat.sub_le_sub_left hj _))
  have hY : Cat.Listed (𝐘) := rotTops_listed Cat ws hW _
  rw [ht, ← hm.top_wire hl, hp.top_wire hl', wireBaseV_append _ he.sub, rotOut_D T P.X hσ hY,
    permLift_mul]
  have hcomp : (𝐑) = CExpr.comp (𝐜) (.comp (𝐢₁) (.tensor (𝐚) (.tensor (𝐁) (𝐝)))) := rfl
  rw [hcomp]
  simp only [wireBaseV]

end Arm





section Match

variable (ss : List (𝐒)) (dJ : 𝔻) (c₁ c₂ : List Item)
local notation "𝐘" => Cat.pws ws (Cat.ports ws c₁)
local notation "𝐙" => Cat.pws ws (Cat.ports ws c₂)
local notation "𝐐" => rotPorts Cat ws c₁
local notation "𝐏" => Cat.idPorts ws (Cat.ports ws c₁)
local notation "𝐌" => 𝐅 (rotMidDisc Cat ws oR oL ss (𝐐) dJ)
local notation "𝐉" => 𝐅 dJ
local notation "𝐑" => 𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)
local notation "𝐐₀" => Cat.idPorts ws (dualPorts (Cat.ports ws c₁))
local notation "𝐕" => wireBaseV (𝐌) (rotMidPath oR oL ss (𝐐))

omit hact hone hW in
/-- The output of the final text cap and its identities is the output before the cap. -/
theorem rotTops_text_out (J : CExpr P.R.signature) (ps rest : List (ℕ × Bool))
    (hj : 𝐨 J = 𝐰 (Cat.pws ws ps ++ Cat.pws ws rest)) :
    𝐨 (.tensor (Cat.idPorts ws (dualPorts ps)) (.tensor J (Cat.idPorts ws ps))) =
      𝐨 (.tensor (Cat.capPorts ws ps) (Cat.idPorts ws (rest ++ ps))) := by
  have hi (s : List (ℕ × Bool)) : 𝐨 (Cat.idPorts ws s) = 𝐰 (Cat.pws ws s) := by
    rw [outPC, (rot_idPorts_letters Cat ws _).2]
  have hw : Cat.pws ws (rest ++ ps) = Cat.pws ws rest ++ Cat.pws ws ps := by
    simp only [PlusCatalogue.pws, List.flatMap_append]
  rw [outPC_tensor, outPC_tensor, outPC_tensor, rotTops_cap Cat ws T, hi, hi, hi, hj, pws_dualPorts,
    rotOut_dual T P.X hσ, hw]
  simp only [List.map_append, wordPerm_append, mul_one, mul_assoc, mul_inv_cancel]

local notation "𝐀₀" => CExpr.tensor (Cat.idPorts ws Lw) (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁)))
local notation "𝐁₀" => CExpr.tensor G (𝐏)
local notation "𝐓₀" => Cat.rotMapE ws J G Lw (Cat.ports ws c₁) (Cat.ports ws c₂)

/-- The top of the full rotation at the actual text and disc expressions.
The split of the child target controls both final pairings. -/
theorem rotTops_match {J G : CExpr P.R.signature} {Lw : List (ℕ × Bool)}
    {yT yD : List (Fin d)} {vT vD : ℕ} {l lD : H}
    (hg : Occless G) (hJ : 𝐨 (𝐉) = 𝐨 J) (hj : 𝐨 J = 𝐰 ((𝐘) ++ (𝐙)))
    (hl : RotTopLabels code (𝐌).varKinds yD vD (nVars (𝐌) - nVars (𝐉)))
    (ht : 𝐫 J yT (vT + nVars (𝐀₀) + nVars (𝐁₀) + nVars (𝐐₀)) (permLift (𝐨 (𝐏)) l) =
      𝐫 (𝐉) yD (𝐕 vD) (permLift (𝐨 (𝐏)) lD)) :
    𝐫 (𝐓₀) yT vT l = 𝐫 (𝐑) yD vD lD := by
  have hd := rotTops_pair_out Cat ws T hσ hW oR oL ss c₁ c₂ dJ (hJ.trans hj)
  have hm := rotTops_mid_child Cat ws T code act hact hone hσ hW oR oL ss dJ c₁
  let A := CExpr.tensor (𝐈 []) (.tensor (Cat.capPorts ws (Section14Composite.leafPorts Cat ws (𝐘)))
    (𝐈 ((𝐙) ++ (𝐘))))
  have he : (𝐑) = CExpr.comp (𝐌) A := rfl
  have hA : Occless A := ⟨occless_idPorts Cat ws _, occless_capPorts Cat ws _, occless_idPorts Cat ws _⟩
  have h₁ : Occless (𝐀₀) := ⟨occless_idPorts Cat ws _, occless_cupPorts Cat ws _⟩
  have h₂ : Occless (𝐁₀) := ⟨hg, occless_idPorts Cat ws _⟩
  have h₃ : Occless (Cat.rotZ ws (Cat.ports ws c₁) (Cat.ports ws c₂)) :=
    ⟨occless_capPorts Cat ws _, occless_idPorts Cat ws _⟩
  rw [he, rotTop_post hact hone hA.occFree hd, hm.top_wire hl, PlusCatalogue.rotMapE,
    rotTop_map hact hone h₁ h₂ (occless_idPorts Cat ws _) (occless_idPorts Cat ws _) h₃
      (rotArm_idPorts_eq Cat ws T _) (rotTops_text_out Cat ws T hσ J _ _ hj)]
  exact ht

end Match


end SymPlGH.Paper.Section14Record
