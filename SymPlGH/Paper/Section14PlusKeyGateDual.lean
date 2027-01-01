module

public import SymPlGH.Paper.Section14PlusKeyGateInter

/-!
# Passing a dual colour through a concatenated word

The two halves of the crossing can be separated by inserting a cup and a
cap at their common colour. Only the snake on that colour is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable {C : GateData T S}

local notation "𝐈" => ids C

/-- The value of the dual crossing, in the order of the gates of `crossDualXW`. -/
def dualCross (A u v : List (Fin n)) (η E ε : GateValue C) : GateValue C :=
  (𝐈 u ⊠ₗ 𝐈 A ⊠ₗ η) ≫ₗ (𝐈 u ⊠ₗ E ⊠ₗ 𝐈 v) ≫ₗ (ε ⊠ₗ 𝐈 A ⊠ₗ 𝐈 v)

private theorem dWhiskL (X : List (Fin n)) (a b : GateValue C) (h : a.tgt = b.src) :
    𝐈 X ⊠ₗ (a ≫ₗ b) = 𝐈 X ⊠ₗ a ≫ₗ 𝐈 X ⊠ₗ b := by
  rw [tensor_comp _ _ _ _ rfl h, show 𝐈 X ≫ₗ 𝐈 X = 𝐈 X from ids_comp (𝐈 X)]

private theorem dWhiskR (Y : List (Fin n)) (a b : GateValue C) (h : a.tgt = b.src) :
    (a ≫ₗ b) ⊠ₗ 𝐈 Y = a ⊠ₗ 𝐈 Y ≫ₗ b ⊠ₗ 𝐈 Y := by
  rw [tensor_comp _ _ _ _ h rfl, show 𝐈 Y ≫ₗ 𝐈 Y = 𝐈 Y from ids_comp (𝐈 Y)]

private theorem dExchange (f g : GateValue C) :
    f ⊠ₗ 𝐈 g.src ≫ₗ 𝐈 f.tgt ⊠ₗ g = f ⊠ₗ g := by
  rw [tensor_comp _ _ _ _ rfl rfl, comp_ids, ids_comp]

private theorem dExchange' (f g : GateValue C) :
    𝐈 f.src ⊠ₗ g ≫ₗ f ⊠ₗ 𝐈 g.tgt = f ⊠ₗ g := by
  rw [tensor_comp _ _ _ _ rfl rfl, ids_comp, comp_ids]

private theorem dReorder (a b c d c' b' : GateValue C)
    (h : a.tgt = b.src) (k : b.tgt = c.src) (l : c.tgt = d.src)
    (h' : a.tgt = c'.src) (k' : c'.tgt = b'.src) (l' : b'.tgt = d.src)
    (he : b ≫ₗ c = c' ≫ₗ b') :
    (a ≫ₗ b) ≫ₗ (c ≫ₗ d) = (a ≫ₗ c') ≫ₗ (b' ≫ₗ d) := by
  rw [comp_assoc _ _ _ h (by rw [src_comp l, k]),
    comp_assoc _ _ _ h' (by rw [src_comp l', k']),
    ← comp_assoc _ _ _ k l, ← comp_assoc _ _ _ k' l', he]

/-- Cancelling a cup against a cap between two gates. -/
private theorem dYank (X Y A B m v : List (Fin n)) (Z W η ε : GateValue C)
    (hz : Z.src = X ++ m) (hz' : Z.tgt = A)
    (hw : W.src = B) (hw' : W.tgt = m ++ Y)
    (hη : η.src = []) (hη' : η.tgt = m ++ v)
    (hε : ε.src = v ++ m) (hε' : ε.tgt = [])
    (hsnake : η ⊠ₗ 𝐈 m ≫ₗ 𝐈 m ⊠ₗ ε = 𝐈 m) :
    ((𝐈 X ⊠ₗ η ≫ₗ Z ⊠ₗ 𝐈 v) ⊠ₗ 𝐈 B ≫ₗ 𝐈 A ⊠ₗ (𝐈 v ⊠ₗ W ≫ₗ ε ⊠ₗ 𝐈 Y)) =
      (𝐈 X ⊠ₗ W ≫ₗ Z ⊠ₗ 𝐈 Y) := by
  have hswap : (Z ⊠ₗ 𝐈 v) ⊠ₗ 𝐈 B ≫ₗ 𝐈 A ⊠ₗ 𝐈 v ⊠ₗ W =
      𝐈 (𝐈 X ⊠ₗ η).tgt ⊠ₗ W ≫ₗ Z ⊠ₗ 𝐈 (ε ⊠ₗ 𝐈 Y).src := by
    rw [tensor_assoc, ids_tensor_ids]
    have h := (dExchange Z (𝐈 v ⊠ₗ W)).trans (dExchange' Z (𝐈 v ⊠ₗ W)).symm
    rw [← tensor_assoc (𝐈 Z.src) (𝐈 v) W, ids_tensor_ids] at h
    simpa only [tensor_tgt, tensor_src, ids_tgt, ids_src, hz, hz', hw, hw', hη', hε,
      List.append_assoc] using h
  have houter :
      ((𝐈 X ⊠ₗ η ≫ₗ Z ⊠ₗ 𝐈 v) ⊠ₗ 𝐈 B ≫ₗ 𝐈 A ⊠ₗ (𝐈 v ⊠ₗ W ≫ₗ ε ⊠ₗ 𝐈 Y)) =
        ((𝐈 X ⊠ₗ η) ⊠ₗ W ≫ₗ Z ⊠ₗ ε ⊠ₗ 𝐈 Y) := by
    rw [dWhiskR _ _ _ (by simp [hz, hη']), dWhiskL _ _ _ (by simp [hw', hε])]
    rw [← dExchange (𝐈 X ⊠ₗ η) W, ← dExchange Z (ε ⊠ₗ 𝐈 Y), hw, hz']
    apply dReorder _ _ _ _ _ _ _ _ _ _ _ _ hswap <;> simp [*]
  rw [houter, ← dExchange' (𝐈 X ⊠ₗ η) W, ← dExchange' Z (ε ⊠ₗ 𝐈 Y)]
  simp only [tensor_src, tensor_tgt, ids_src, ids_tgt, hz, hw', hη, hε', List.append_nil, List.nil_append]
  have hmid :
      (𝐈 X ⊠ₗ η) ⊠ₗ 𝐈 (m ++ Y) ≫ₗ 𝐈 (X ++ m) ⊠ₗ ε ⊠ₗ 𝐈 Y = 𝐈 (X ++ m ++ Y) := by
    have h := congrArg (fun f => 𝐈 X ⊠ₗ (f ⊠ₗ 𝐈 Y)) hsnake
    rw [dWhiskR _ _ _ (by simp [hη', hε]), dWhiskL _ _ _ (by simp [hη', hε])] at h
    simp only [tensor_assoc, ids_tensor_ids] at h
    rw [tensor_assoc, ← ids_tensor_ids C X m, tensor_assoc, List.append_assoc X m Y]
    exact h
  rw [comp_assoc _ _ _ (by simp [hw', hη]) (by
        rw [src_comp (by simp [hε', hz])]
        simp [hη', hε]),
      ← comp_assoc ((𝐈 X ⊠ₗ η) ⊠ₗ 𝐈 (m ++ Y)) _ _ (by simp [hη', hε]) (by simp [hz, hε']), hmid]
  rw [show 𝐈 (X ++ m ++ Y) ≫ₗ Z ⊠ₗ 𝐈 Y = Z ⊠ₗ 𝐈 Y by
    simpa only [tensor_src, ids_src, hz, List.append_assoc] using ids_comp (Z ⊠ₗ 𝐈 Y)]

/-- Factor the dual crossing of a word. The colour first passes `B` then
`A` from the right. Its dual passes `A` then `B` from the left. -/
theorem dualCross_append (A B u v w k m l : List (Fin n)) (η F G ε ηm εm : GateValue C)
    (hη : η.src = []) (hη' : η.tgt = l ++ w)
    (hf : F.src = A ++ m) (hf' : F.tgt = k ++ A)
    (hg : G.src = B ++ l) (hg' : G.tgt = m ++ B)
    (hε : ε.src = u ++ k) (hε' : ε.tgt = [])
    (hηm : ηm.src = []) (hηm' : ηm.tgt = m ++ v)
    (hεm : εm.src = v ++ m) (hεm' : εm.tgt = [])
    (hsnake : ηm ⊠ₗ 𝐈 m ≫ₗ 𝐈 m ⊠ₗ εm = 𝐈 m) :
    dualCross (A ++ B) u w η (𝐈 A ⊠ₗ G ≫ₗ F ⊠ₗ 𝐈 B) ε =
      dualCross A u v ηm F ε ⊠ₗ 𝐈 B ≫ₗ 𝐈 A ⊠ₗ dualCross B v w η G εm := by
  let Z := 𝐈 u ⊠ₗ F ≫ₗ ε ⊠ₗ 𝐈 A
  let W := 𝐈 B ⊠ₗ η ≫ₗ G ⊠ₗ 𝐈 w
  have hZ : (𝐈 u ⊠ₗ F).tgt = (ε ⊠ₗ 𝐈 A).src := by simp [hf', hε]
  have hW : (𝐈 B ⊠ₗ η).tgt = (G ⊠ₗ 𝐈 w).src := by simp [hg, hη']
  have hz : Z.src = (u ++ A) ++ m := by unfold Z; rw [src_comp hZ]; simp [hf]
  have hz' : Z.tgt = A := by unfold Z; rw [tgt_comp hZ]; simp [hε']
  have hw : W.src = B := by unfold W; rw [src_comp hW]; simp [hη]
  have hw' : W.tgt = m ++ (B ++ w) := by unfold W; rw [tgt_comp hW]; simp [hg']
  have hleft : dualCross A u v ηm F ε = 𝐈 (u ++ A) ⊠ₗ ηm ≫ₗ Z ⊠ₗ 𝐈 v := by
    unfold dualCross Z
    rw [dWhiskR _ _ _ hZ, ← ids_tensor_ids C u A]
    simp only [tensor_assoc]
  have hright : dualCross B v w η G εm = 𝐈 v ⊠ₗ W ≫ₗ εm ⊠ₗ 𝐈 (B ++ w) := by
    unfold dualCross W
    rw [dWhiskL _ _ _ hW, ← ids_tensor_ids C B w,
      comp_assoc _ _ _ (by simp [hη', hg]) (by simp [hg', hεm])]
  rw [hleft, hright, dYank _ _ _ _ _ _ _ _ _ _ hz hz' hw hw' hηm hηm' hεm hεm' hsnake]
  unfold dualCross W Z
  have hfg : (𝐈 A ⊠ₗ G).tgt = (F ⊠ₗ 𝐈 B).src := by simp [hg', hf]
  rw [dWhiskL _ _ _ hW, dWhiskR _ _ _ hZ,
      dWhiskR _ _ _ hfg, dWhiskL _ _ _ (by simp [hg', hf])]
  rw [comp_assoc _ _ _ (by simp [hg', hf]) (by simp [hf', hε])]
  rw [comp_assoc _ _ _ (by simp [hg, hη']) (by
    rw [src_comp (by simp [hf', hε])]
    simp [hg', hf])]
  rw [← ids_tensor_ids C A B, ← ids_tensor_ids C u A, ← ids_tensor_ids C B w]
  simp only [tensor_assoc]


end GateValue
end SymPlGH.Paper.StepsDiscs
