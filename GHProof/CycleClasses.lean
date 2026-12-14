import Mathlib






























set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000000

open scoped BigOperators

namespace GHProof.CycleClasses

/-! ## 1. 对象：长度 4 的三元词（3^4 = 81） -/

/-- 三个分量字母：0 = P，1 = D，2 = K。 -/
abbrev Letter := Fin 3

/-- 词 = 长度 4 的三元词（指标 i : Fin 4 处的字母），共 3^4 = 81 个。 -/
abbrev Word := Fin 4 → Fin 3

/-- Word 的列表编码（按指标 0,1,2,3），用于搬运 List (Fin 3) 的字典序。 -/
def wordToList (w : Word) : List (Fin 3) := [w 0, w 1, w 2, w 3]

lemma wordToList_injective : Function.Injective wordToList := by
  intro u v h
  funext i
  fin_cases i
  · exact (by simpa [wordToList] using congrArg (fun l : List (Fin 3) => l.head!) h)
  · exact (by simpa [wordToList] using congrArg (fun l : List (Fin 3) => l.tail!.head!) h)
  · exact (by simpa [wordToList] using congrArg (fun l : List (Fin 3) => l.tail!.tail!.head!) h)
  · exact (by simpa [wordToList] using congrArg (fun l : List (Fin 3) => l.tail!.tail!.tail!.head!) h)

/-- Word 上的字典序线性序（搬运 List (Fin 3) 的字典序）。 -/
instance : LinearOrder Word := LinearOrder.lift' wordToList wordToList_injective

/-! ## 2. 旋转（C_4 循环） -/

/-- 循环移位 r 步：(rotate r w) i = w (i + r)，指标在 Fin 4 中 mod 4。 -/
def rotate (r : Fin 4) (w : Word) : Word := fun i => w (i + r)

/-- rotate 0 = id。 -/
lemma rotate_zero (w : Word) : rotate 0 w = w := by
  ext i; simp [rotate]

/-- rotate 与 Fin 4 加法相容：rotate r (rotate s w) = rotate (r + s) w。 -/
lemma rotate_add (r s : Fin 4) (w : Word) : rotate r (rotate s w) = rotate (r + s) w := by
  ext i; simp [rotate, add_assoc]

/-- rotate (−r) 是 rotate r 的逆。 -/
lemma rotate_neg (r : Fin 4) (w : Word) : rotate (-r) (rotate r w) = w := by
  ext i; simp [rotate, add_assoc]

/-- 等价关系：存在一个旋转把 u 变到 v（C_4 循环旋转）。 -/
def eqv (u v : Word) : Prop := ∃ r : Fin 4, rotate r u = v

/-! ## 3. 规范代表：字典序最小旋转 -/

/-- w 的轨道 = w 的全部 4 个旋转。 -/
def orbit (w : Word) : Finset Word :=
  Finset.univ.image (fun r : Fin 4 => rotate r w)

/-- 轨道非空（含 w 自身，即 r = 0）。 -/
lemma orbit_nonempty (w : Word) : (orbit w).Nonempty := by
  refine ⟨w, ?_⟩
  rw [orbit, Finset.mem_image]
  refine ⟨0, Finset.mem_univ _, ?_⟩
  rw [rotate_zero]

/-- 规范代表 = 轨道中的字典序最小元。 -/
def canon (w : Word) : Word :=
  Finset.min' (orbit w) (orbit_nonempty w)

/-- 规范代表集合 = 24 个等价类的代表元集合。 -/
def canonSet : Finset Word :=
  Finset.univ.image canon

/-! ## 4. 主定理：等价类个数 = 24 -/



theorem cycle_classes_card : canonSet.card = 24 := by
  rw [canonSet]
  decide

/-! ## 5. 代表元表（24 个规范代表，字典序最小旋转） -/

/-- 24 个规范代表（字典序最小旋转；0=P,1=D,2=K），即 canonSet 的元素表。 -/
noncomputable def representatives : List Word := canonSet.toList

/-- 代表元表 = 规范代表集合。 -/
theorem representatives_eq_canonSet : representatives.toFinset = canonSet := by
  rw [representatives]
  exact Finset.toList_toFinset canonSet

/-- 代表元恰 24 个（与主定理一致）。 -/
theorem representatives_card : representatives.toFinset.card = 24 := by
  rw [representatives_eq_canonSet, cycle_classes_card]

/-! ## 6. m = #K 分层（6/8/7/2/1） -/

/-- m = #K = 词中 "2"（=K）的个数（用 Finset.card 计数）。 -/
def mK (w : Word) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => w i = 2)).card


theorem mK_stratification :
    (canonSet.filter (fun w => mK w = 0)).card = 6 ∧
    (canonSet.filter (fun w => mK w = 1)).card = 8 ∧
    (canonSet.filter (fun w => mK w = 2)).card = 7 ∧
    (canonSet.filter (fun w => mK w = 3)).card = 2 ∧
    (canonSet.filter (fun w => mK w = 4)).card = 1 := by
  rw [canonSet]
  decide

end GHProof.CycleClasses

#print axioms GHProof.CycleClasses.cycle_classes_card
#print axioms GHProof.CycleClasses.representatives_card
#print axioms GHProof.CycleClasses.mK_stratification
