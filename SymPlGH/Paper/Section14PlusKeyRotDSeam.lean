module
public import SymPlGH.Paper.Section14PlusKeyRotDCtx
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
attribute [local instance] Classical.propDecidable
variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {X : CompressedExpansion P.R.signature} {H : Type} [Group H] {σ : Fin P.R.letters → H}
set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" d:max => flatten Cat r.program (Disc.term (𝐊) d)
local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐂" => rotDCtx X (𝐖) σ
local notation "ΔP" => Disc Letter (Section14Composite.Piece P)


def rotDHeadKeys (i : ℕ) (hasR hasL : Bool) (m : ℕ) :=
  (if hasL then seamKeys i false m (seamCtrA false m) (seamCtrI false m) else []) ++
  (if hasR then seamKeys i true m (seamCtrA true m) (seamCtrI true m) else [])

def rotDHeadPerm (H : Type) [Group H] (hasR hasL : Bool) : List H :=
  (if hasL then [1,1,1] else []) ++ (if hasR then [1,1,1] else [])

theorem rotDHead_length (i m : ℕ) (hasR hasL : Bool) :
    (rotDHeadPerm H hasR hasL).length = (rotDHeadKeys i hasR hasL m).length := by
  cases hasL <;> cases hasR <;> rfl

theorem rotDHead_hit {i m t p : ℕ} {hasR hasL s : Bool}
    (hk : (rotDHeadKeys i hasR hasL m)[p]? = some (PlusVarKey.trans i s t)) :
    t = m ∧ (rotDHeadPerm H hasR hasL)[p]? = some 1 := by
  have h₁ := List.mem_of_getElem? hk
  have h₂ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hp, -⟩ := h₂
  rw [← rotDHead_length (H := H)] at hp
  constructor
  · cases hasL <;> cases hasR <;> simp [rotDHeadKeys, seamKeys] at h₁ <;> grind
  · have e : rotDHeadPerm H hasR hasL = List.replicate (rotDHeadKeys i hasR hasL m).length (1 : H) := by
      cases hasL <;> cases hasR <;> rfl
    rw [e] at hp ⊢
    simp only [List.length_replicate] at hp
    simp [hp]

def rotDSeamKeys (i : ℕ) (hasR hasL : Bool) (m n : ℕ) :=
  ((List.range n).map (· + m)).flatMap (rotDHeadKeys i hasR hasL)

theorem rotDSeamKeys_succ (i : ℕ) (hasR hasL : Bool) (m n : ℕ) :
    rotDSeamKeys i hasR hasL m (n + 1) =
      rotDHeadKeys i hasR hasL m ++ rotDSeamKeys i hasR hasL (m + 1) n := by
  have e : ((List.range (n + 1)).map (· + m)) = m :: ((List.range n).map (· + (m + 1))) := by
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    congr 1
    · omega
    · refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply]
      omega
  simp only [rotDSeamKeys, e, List.flatMap_cons]

theorem rotDPerm_cons (q : ℕ × Bool) (D : List (ℕ × Bool)) :
    wordPerm σ ((WordNode.dualWord (Cat.pws r.program (q :: D))).map X.letterOf) =
      wordPerm σ ((WordNode.dualWord (Cat.pws r.program [q])).map X.letterOf) *
      wordPerm σ ((WordNode.dualWord (Cat.pws r.program D)).map X.letterOf) := by
  have e : Cat.pws r.program (q :: D) = Cat.pws r.program [q] ++ Cat.pws r.program D := by
    simp [PlusCatalogue.pws]
  rw [e, show WordNode.dualWord (Cat.pws r.program [q] ++ Cat.pws r.program D) =
    WordNode.dualWord (Cat.pws r.program D) ++ WordNode.dualWord (Cat.pws r.program [q]) by
      simp [WordNode.dualWord, List.map_append, List.reverse_append], List.map_append, wordPerm_append]

theorem rotDSeam_hit {i tR tL j k : ℕ} {cands : Bool → List Letter} {oR oL : Option (RotSide P)}
    {D₀ : List (ℕ × Bool)} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hpws : ∀ ps, Cat.Listed (Cat.pws r.program ps))
    (hcol : wordPerm σ ((rotSideColours Cat oL).map X.letterOf) = 1)
    (Δ : ΔP) :
    ∀ (n m : ℕ) (D : List (ℕ × Bool)) {ss : List (Option (RotSide P) × Option (RotSide P))},
      D.length = n + 1 →
      seamsOf Cat r.program 𝐥 cands i oR oL D₀ m n = some ss →
      ∀ {p : ℕ} {s : Bool} {t : ℕ}, (rotDSeamKeys i oR.isSome oL.isSome m n)[p]? = some (PlusVarKey.trans i s t) →
        m ≤ t ∧ t < m + n ∧
        (𝐂 (𝐅 (rotWraps' Cat r.program oR oL ss D Δ)))[p]? =
          some (wordPerm σ ((WordNode.dualWord (Cat.pws r.program (D.take (t + 1 - m)))).map X.letterOf))
  | 0, _, _, _, _, _, p, s, t, hk => by simp [rotDSeamKeys] at hk
  | n + 1, m, D, ss, hD, hs, p, s, t, hk => by
    rcases D with _ | ⟨q, _ | ⟨q', rest⟩⟩
    · simp at hD
    · simp at hD
    simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨pR, hR, pL, hL, ss', hss', rfl⟩ := hs
    rw [rotDSeamKeys_succ] at hk
    simp only [rotWraps', List.headD_cons, List.tail_cons, rotDCtx_rotWrap hpws,
      rotDCtx_seamDisc hi hR hL hcol, List.getElem?_map]
    by_cases hp : p < (rotDHeadKeys i oR.isSome oL.isSome m).length
    · rw [List.getElem?_append_left hp] at hk
      obtain ⟨rfl, hk'⟩ := rotDHead_hit (H := H) hk
      refine ⟨le_rfl, by omega, ?_⟩
      have hlt : p < (rotDHeadPerm H oR.isSome oL.isSome).length := by
        rw [rotDHead_length (i := i) (m := t)]; exact hp
      unfold rotDHeadPerm at hlt hk'
      rw [List.getElem?_append_left hlt, hk']
      simp
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hp)] at hk
      have hd : (q' :: rest).length = n + 1 := Nat.succ.inj hD
      obtain ⟨hle, hlt, ih⟩ := rotDSeam_hit hi hpws hcol Δ n (m+1) (q' :: rest) hd hss' hk
      refine ⟨by omega, by omega, ?_⟩
      have ha := rotDHead_length (H := H) i m oR.isSome oL.isSome
      have hge : (rotDHeadPerm H oR.isSome oL.isSome).length ≤ p := ha.trans_le (Nat.le_of_not_gt hp)
      unfold rotDHeadPerm at hge ha
      rw [List.getElem?_append_right hge, ha, ih, Option.map_some, show t + 1 - m = (t + 1 - (m + 1)) + 1 by omega,
        List.take_succ_cons, rotDPerm_cons q ((q' :: rest).take (t + 1 - (m + 1)))]

end SymPlGH.Paper.Section14Record
