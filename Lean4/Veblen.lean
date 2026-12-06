/-
  `veblen.md` 的 Lean 4 形式化。

  约定与说明：

  * 记号中的 `On` 用 Mathlib 的 `Ordinal` 表示。
  * `cof(x)` 在本系统中取 `0`、`1` 或 `ω`，因此用 `Cof` 类型表示。
  * 基本列 `x[n]` 的下标取自然数 `Nat`（表示 `n < ω`）。
  * 文档中的递归（`pred`, `fund`, `gt`, `tri`）不一定是结构递归，
    因此用 `partial def` 实现：可以计算（`#eval`），但不能直接用于证明。
  * `o(x)` 定义为真正的序数，二元版本用 Mathlib 的 `Ordinal.veblen`；
    有限维版本用 Veblen 函数的右嵌套解释（见 `oPhi` / `oChain`）。
  * 有限维的 `T/PT` 附带条件按“指标不全为零”实现（见 `validArgs`）；
    全零指标且参数个数 ≥2 的项不在 `T` 中，`fund` 对其返回 `none`。
-/
import Mathlib

set_option linter.unusedSimpArgs false

namespace Veblen

/-- 共尾度：文档中的 `cof` 取 `0`、`1` 或 `ω`。 -/
inductive Cof where
  | zero
  | one
  | omega
  deriving DecidableEq, Repr

instance : Inhabited Cof := ⟨.zero⟩


/-! ## 1.1 二元 Veblen 函数 -/

namespace Binary

mutual
  /-- 二元 Veblen 记号的项。 -/
  inductive T where
    | zero : T
    | add : PT → T → T
    | phi : T → T → T
  deriving DecidableEq, Repr

  /-- 主项：`0` 与 `φ_a(b)`。 -/
  inductive PT where
    | zero : PT
    | phi : T → T → PT
  deriving DecidableEq, Repr
end

instance : Inhabited T := ⟨.zero⟩
instance : Inhabited PT := ⟨.zero⟩

/-- 把主项看成项。 -/
def PT.toT : PT → T
  | .zero => .zero
  | .phi a b => .phi a b

instance : Coe PT T := ⟨PT.toT⟩

/-- `1 = φ_0(0)`。 -/
def onePT : PT := .phi .zero .zero

/-- `1 = φ_0(0)`。 -/
def one : T := onePT.toT

/-- 在项 `x` 的最右端追加主项 `p`，即计算 `x + p`。 -/
def addPT : T → PT → T
  | .zero, p => p.toT
  | .add a b, p => .add a (addPT b p)
  | .phi a b, p => .add (PT.phi a b) p.toT

/-- 前驱（若存在）。 -/
partial def pred : T → Option T
  | .zero => none
  | .phi a b => if a == .zero && b == .zero then some .zero else none
  | .add a b =>
      if b == .zero then pred a.toT
      else
        match pred b with
        | some b' => if b' == .zero then some a.toT else some (.add a b')
        | none => none

/-- 共尾度（文档第 3 条）：`cof(0)=0`，`cof(φ_0(0))=1`，其余为 `ω`。 -/
def cof : T → Cof
  | .zero => .zero
  | .add _ b => cof b
  | .phi a b => if a == .zero && b == .zero then .one else .omega

/-- 基本列 `x[n]`。对 `n ≥ cof(x)` 采用文档约定 `x[n] = x`。 -/
partial def fund : T → Nat → Option T
  | .zero, _ => some .zero
  | .add a b, n => (fund b n).map fun bn => .add a bn
  | .phi a b, n =>
      if a == .zero && b == .zero then
        -- x = 1
        if n = 0 then some .zero else some (.phi a b)
      else if a == .zero then
        -- x = φ_0(b)，b ≠ 0
        if cof b == .one then
          -- b = b' + 1
          match pred b with
          | some b' =>
              let p : PT := PT.phi a b'
              if n = 0 then some p.toT
              else (fund (.phi a b) (n - 1)).map fun xn => addPT xn p
          | none => none
        else
          -- b 为极限
          (fund b n).map fun bn => .phi a bn
      else
        match pred a with
        | some a' =>
            if b == .zero then
              -- a = a' + 1, b = 0
              if n = 0 then some (.phi a' .zero)
              else (fund (.phi a b) (n - 1)).map fun xn => .phi a' xn
            else if cof b == .one then
              -- a = a' + 1, b = b' + 1
              match pred b with
              | some b' =>
                  if n = 0 then some (addPT (PT.phi a b').toT onePT)
                  else (fund (.phi a b) (n - 1)).map fun xn => .phi a' xn
              | none => none
            else
              -- a = a' + 1, b 为极限
              (fund b n).map fun bn => .phi a bn
        | none =>
            -- a 为极限
            if cof b == .omega then
              (fund b n).map fun bn => .phi a bn
            else
              (fund a n).map fun an => .phi an b

/- 项的序数解释。 -/
mutual
  noncomputable def o : T → Ordinal
    | .zero => 0
    | .add a b => oPT a + o b
    | .phi a b => Ordinal.veblen (o a) (o b)
end

/-- 项的（语法）序关系 `x > y`。 -/
partial def gt : T → T → Bool
  | .zero, _ => false
  | .add a b, .add c d =>
      if gt a.toT c.toT then true
      else if a.toT == c.toT then gt b d
      else false
  | .add a b, .phi c d => gt (.add a b) (.add (PT.phi c d) .zero)
  | .add _ _, .zero => true
  | .phi _ _, .zero => true
  | .phi a b, .add c d => gt (.add (PT.phi a b) .zero) (.add c d)
  | .phi a b, .phi c d =>
      if a == c then gt b d
      else if gt a c then gt (.phi a b) d
      else gt b (.phi c d)

/-- `x ≥ y`。 -/
def ge (x y : T) : Bool := !gt y x

/-- `x < y`。 -/
def lt (x y : T) : Bool := gt y x

/-- `x ≤ y`。 -/
def le (x y : T) : Bool := !gt x y

/-- `gt` 的命题形式。 -/
def Gt (x y : T) : Prop := gt x y = true

/-- `ge` 的命题形式。 -/
def Ge (x y : T) : Prop := ge x y = true

/- 良构项集合 `OT`。 -/
mutual
  def OT : T → Prop
    | .zero => True
    | .add a b => OTPT a ∧ OT b ∧ a ≠ .zero ∧ b ≠ .zero ∧ Ge a.toT b
    | .phi a b => OT a ∧ OT b ∧ (b = .zero ∨ Gt (.phi a b) b)

  def OTPT : PT → Prop
    | .zero => True
    | .phi a b => OT a ∧ OT b ∧ (b = .zero ∨ Gt (.phi a b) b)
end

end Binary

/-! ## 1.2 有限维 Veblen 函数 -/

namespace FinDim

mutual
  /-- 有限维 Veblen 记号的项。
      `φ(a_L, …, a_0)` 用列表 `[a_L, …, a_0]` 表示（表头是 a_L，表尾是 a_0）。 -/
  inductive T where
    | zero : T
    | add : PT → T → T
    | phi : List T → T

  /-- 主项。 -/
  inductive PT where
    | zero : PT
    | phi : List T → PT
end

instance : Inhabited T := ⟨.zero⟩
instance : Inhabited PT := ⟨.zero⟩

/-- 把主项看成项。 -/
def PT.toFT : PT → T
  | .zero => .zero
  | .phi xs => .phi xs

instance : Coe PT T := ⟨PT.toFT⟩

/-- `1 = φ(0)`。 -/
def onePT : PT := .phi [.zero]

/-- `1 = φ(0)`。 -/
def one : T := onePT.toFT

/- 项的规模，用于良基递归。 -/
mutual
  def sizeT : T → Nat
    | .zero => 0
    | .add a b => sizePT a + sizeT b + 1
    | .phi args => sizeArgs args + 1

  def sizePT : PT → Nat
    | .zero => 0
    | .phi args => sizeArgs args + 1

  def sizeArgs : List T → Nat
    | [] => 0
    | a :: rest => sizeT a + sizeArgs rest + 1
end

/- 语法相等（由于 `φ` 的参数是 `List T`，Lean 不能自动派生 `DecidableEq`）。 -/
mutual
  def beqT : T → T → Bool
    | .zero, .zero => true
    | .add a b, .add c d => beqPT a c && beqT b d
    | .phi xs, .phi ys => beqArgs xs ys
    | _, _ => false
  termination_by x y => sizeT x + sizeT y
  decreasing_by
    all_goals simp only [sizeT, sizePT, sizeArgs]
    all_goals omega

  def beqPT : PT → PT → Bool
    | .zero, .zero => true
    | .phi xs, .phi ys => beqArgs xs ys
    | _, _ => false
  termination_by x y => sizePT x + sizePT y
  decreasing_by
    all_goals simp only [sizeT, sizePT, sizeArgs]
    all_goals omega

  def beqArgs : List T → List T → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqT x y && beqArgs xs ys
    | _, _ => false
  termination_by xs ys => sizeArgs xs + sizeArgs ys
  decreasing_by
    all_goals simp only [sizeT, sizePT, sizeArgs]
    all_goals omega
end

/-- 是否为 0。 -/
def isZero (x : T) : Bool := beqT x .zero

/-- 所有参数都为 0。 -/
def allZero (args : List T) : Bool := args.all isZero

/-- `φ(0)` 与 `φ(0,0)` 都表示 `1`。 -/
def isOneArgs (args : List T) : Bool :=
  allZero args && (args.length == 1 || args.length == 2)

/-- 文档 `T/PT` 的附带条件。按分解 `A = t ⊕ (s) ⊕ o ⊕ (a)` 的存在性理解：
    一元 `φ(a) = φ_a(0)` 一律允许；参数个数 ≥2 时指标（`dropLast`）不能全为 0。 -/
def validArgs (args : List T) : Bool :=
  !args.isEmpty && (args.length == 1 || (args.dropLast).any fun t => !isZero t)

/-- 文档 3.1：`toseq(a_0, …, a_{n-1}) = φ(a_0, …, a_{n-1})`。
    本文件中列表按文档书写顺序存放：表头是最高指标，表尾是参数。 -/
def toseq (A : List T) : T := .phi A

/-- 文档 3.2：序列拼接。 -/
def oplus (A B : List T) : List T := A ++ B

/-- 文档 3.3：取序列最后一项。 -/
def seqLast (A : List T) : T := (A.getLast?).getD .zero

/-- 文档 3.4：序列长度。 -/
def seqLength (A : List T) : Nat := A.length

/-- 在项 `x` 的最右端追加主项 `p`。 -/
def addPT : T → PT → T
  | .zero, p => p.toFT
  | .add a b, p => .add a (addPT b p)
  | .phi xs, p => .add (PT.phi xs) p.toFT

/-- 前驱（若存在）。 -/
partial def pred : T → Option T
  | .zero => none
  | .phi args => if isOneArgs args then some .zero else none
  | .add a b =>
      if isZero b then pred a.toFT
      else
        match pred b with
        | some b' => if isZero b' then some a.toFT else some (.add a b')
        | none => none

/-- 共尾度。`cof(0)=0`，其余除 `1` 外都是极限。 -/
def cof : T → Cof
  | .zero => .zero
  | .add _ b => cof b
  | .phi args => if isOneArgs args then .one else .omega

/-- 辅助函数：在反转后的指标表中寻找最靠右的非零项。
    `k` 是已经越过的零的个数。 -/
def activeIndexAux : List T → Nat → Option (List T × T × Nat)
  | [], _ => none
  | x :: xs, k =>
      if isZero x then activeIndexAux xs (k + 1)
      else some (xs.reverse, x, k + 1)

/-- 对指标表 `[a_L, …, a_1]`，找出最靠右（指标最小）的非零项 `a_i`。
    返回 `(pfx, a_i, i)`，其中 `pfx = [a_L, …, a_{i+1}]`，
    且 `a_{i-1}, …, a_1` 全为 0。 -/
def activeIndex (indices : List T) : Option (List T × T × Nat) :=
  activeIndexAux indices.reverse 0

/-- 基本列（文档第 4 条）。
    分解 `A = t ⊕ (s) ⊕ o ⊕ (a)`：`s` 是最低非零指标，`o` 是紧随其后的零块，
    `a` 是最后（最低位）的参数。`validArgs` 不成立的项返回 `none`。 -/
partial def fund : T → Nat → Option T
  | .zero, _ => some .zero
  | .add a b, n => (fund b n).map fun bn => .add a bn
  | .phi args, n =>
      match args with
      | [] => none
      | [a] =>
          -- φ(a) = φ_a(0)
          if isZero a then
            -- 1 = φ(0)
            if n = 0 then some .zero else some (.phi [a])
          else if cof a == .one then
            match pred a with
            | some a' =>
                let p : PT := .phi [a']
                if n = 0 then some p.toFT
                else (fund (.phi [a]) (n - 1)).map fun xn => addPT xn p
            | none => none
          else
            (fund a n).map fun an => .phi [an]
      | _ =>
          let a0 := seqLast args
          let indices := args.dropLast
          match activeIndex indices with
          | none => none
          | some (pfx, s, i) =>
              let zeros : List T := List.replicate (i - 1) .zero
              if cof s == .one then
                match pred s with
                | some s' =>
                    if isZero a0 then
                      -- s = s'+1，a = 0
                      if n = 0 then
                        some (toseq (pfx ++ [s'] ++ zeros ++ [a0]))
                      else
                        (fund (.phi args) (n - 1)).map fun xn =>
                          toseq (pfx ++ [s'] ++ [xn] ++ zeros)
                    else if cof a0 == .one then
                      -- s = s'+1，a = a'+1
                      match pred a0 with
                      | some a0' =>
                          if n = 0 then
                            some (addPT (toseq (pfx ++ [s'] ++ zeros ++ [a0'])) onePT)
                          else
                            (fund (.phi args) (n - 1)).map fun xn =>
                              toseq (pfx ++ [s'] ++ [xn] ++ zeros)
                      | none => none
                    else
                      -- s = s'+1，a 为极限
                      (fund a0 n).map fun a0n =>
                        toseq (pfx ++ [s'] ++ zeros ++ [a0n])
                | none => none
              else
                -- s 为极限；文档此处写 `a[n]`，按二元版取固定的 `a`
                (fund s n).map fun sn =>
                  toseq (pfx ++ [sn] ++ zeros ++ [a0])

/-- 从表头开始的第一个不同位置。 -/
def firstDiffAux : List T → List T → Nat → Option Nat
  | [], [], _ => none
  | x :: xs, y :: ys, k =>
      if beqT x y then firstDiffAux xs ys (k + 1) else some k
  | _, _, _ => none

/-- 从表头开始的第一个不同位置。 -/
def firstDiff (xs ys : List T) : Option Nat := firstDiffAux xs ys 0

/-- 两个列表逐项语法相等。 -/
def allEqAux : List T → List T → Bool
  | [], [] => true
  | x :: xs, y :: ys => beqT x y && allEqAux xs ys
  | _, _ => false

/-- 文档第 7 条的 `f`：把 `h` 放在 `base` 的第 `i` 位之后，其余位置补 0。 -/
def phiInsert (base : List T) (i : Nat) (h : T) : T :=
  toseq (base.take (i + 1) ++ [h] ++ List.replicate (base.length - i - 2) .zero)

mutual
  /-- 项的序关系 `x > y`（文档第 7 条）。
      `φ` 对 `φ` 的比较按文档的 `▷` / `f` 替换递推实现；
      `f` 的附加条件 `¬∃n∈i(…)` 视为选取 `i` 的说明，未单独检查。 -/
  partial def gt : T → T → Bool
    | .zero, _ => false
    | _, .zero => true
    | .add a b, .add c d =>
        if gt a.toFT c.toFT then true
        else if beqPT a c then gt b d
        else false
    | .add a b, .phi ys => gt (.add a b) (.add (PT.phi ys) .zero)
    | .phi xs, .add c d => gt (.add (PT.phi xs) .zero) (.add c d)
    | .phi xs, .phi ys =>
        -- L1 = L2 且除末位外全部相同：比较末位
        if beqArgs (xs.dropLast) (ys.dropLast) then
          gt (seqLast xs) (seqLast ys)
        else if tri (.phi xs) (.phi ys) then
          match firstDiff xs ys with
          | some i => gt (phiInsert ys i (.phi xs)) (.phi ys)
          | none => false
        else if tri (.phi ys) (.phi xs) then
          match firstDiff ys xs with
          | some i => gt (.phi xs) (phiInsert xs i (.phi ys))
          | none => false
        else false

  /-- `x ▷ y`（文档第 6 条）：长度优先，最高位优先，
      最高位相等时要求“恰有一个坐标不同且更大”。 -/
  partial def tri : T → T → Bool
    | .zero, _ => false
    | _, .zero => true
    | .add _ _, _ => false
    | .phi _, .add _ _ => false
    | .phi xs, .phi ys =>
        if xs.length > ys.length then true
        else if xs.length < ys.length then false
        else
          match xs, ys with
          | [], [] => false
          | x :: _, y :: _ =>
              if gt x y then true
              else if beqT x y then oneDiffGt xs ys
              else false
          | _, _ => false

  /-- 恰好一个坐标不同，且该坐标上 `x_i > y_i`。 -/
  partial def oneDiffGt : List T → List T → Bool
    | [], [] => false
    | x :: xs, y :: ys =>
        if beqT x y then oneDiffGt xs ys
        else gt x y && allEqAux xs ys
    | _, _ => false
end

/-- `x ≥ y`。 -/
def ge (x y : T) : Bool := !gt y x

/-- `x < y`。 -/
def lt (x y : T) : Bool := gt y x

/-- `x ≤ y`。 -/
def le (x y : T) : Bool := !gt x y

/-- `gt` 的命题形式。 -/
def Gt (x y : T) : Prop := gt x y = true

/-- `ge` 的命题形式。 -/
def Ge (x y : T) : Prop := ge x y = true

/-! ### 序数解释 `o` -/

/- 序数解释；用规模作为良基递归的度量。 -/
mutual
  noncomputable def o : T → Ordinal
    | .zero => 0
    | .add a b => oPT a + o b
    | .phi args => oPhi args
  termination_by x => sizeT x
  decreasing_by
    all_goals simp only [sizeT]
    all_goals omega

  noncomputable def oPT : PT → Ordinal
    | .zero => 0
    | .phi args => oPhi args
  termination_by x => sizePT x
  decreasing_by
    all_goals simp only [sizePT]
    all_goals omega

  /-- `φ(a_L, …, a_0)` 的序数解释。 -/
  noncomputable def oPhi : List T → Ordinal
    | [] => 0
    | [a] => Ordinal.veblen (o a) 0
    | a :: b :: rest => Ordinal.veblen (o a) (oChain (b :: rest))
  termination_by xs => sizeArgs xs
  decreasing_by
    all_goals simp only [sizeArgs]
    all_goals omega

  /-- “参数链”的解释：`[a]` 解释为 `o a`，`[a, b, …]` 解释为右嵌套的 Veblen 函数。 -/
  noncomputable def oChain : List T → Ordinal
    | [] => 0
    | [a] => o a
    | a :: b :: rest => Ordinal.veblen (o a) (oChain (b :: rest))
  termination_by xs => sizeArgs xs
  decreasing_by
    all_goals simp only [sizeArgs]
    all_goals omega
end

/- 良构项集合 `OT`（文档第 9 条）。
   `isOT` 是可计算的判定，`OT` 是它的命题形式。
   第 2 条对应参数个数 ≥2：参数都在 `OT` 中、满足 `validArgs`、且 `φ(args) > 每个参数`。
   第 3 条对应一元 `φ(a) = φ_a(0)`：只需 `a ∈ OT`。 -/
mutual
  partial def isOT : T → Bool
    | .zero => true
    | .add a b =>
        isOTPT a && isOT b && !isZero a.toFT && !isZero b && ge a.toFT b
    | .phi args =>
        validArgs args &&
        args.all isOT &&
        (args.length == 1 || args.all fun t => gt (.phi args) t)

  partial def isOTPT : PT → Bool
    | .zero => true
    | .phi args =>
        validArgs args &&
        args.all isOT &&
        (args.length == 1 || args.all fun t => gt (.phi args) t)
end

/-- `x ∈ OT`。 -/
def OT (x : T) : Prop := isOT x = true

/-- `p ∈ OT`。 -/
def OTPT (p : PT) : Prop := isOTPT p = true

end FinDim

end Veblen
