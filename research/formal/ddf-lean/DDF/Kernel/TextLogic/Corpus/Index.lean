import DDF.Kernel.TextLogic.Corpus.Part20
import DDF.Kernel.TextLogic.Corpus.Part21
import DDF.Kernel.TextLogic.Corpus.Part22
import DDF.Kernel.TextLogic.Corpus.Part23
import DDF.Kernel.TextLogic.Corpus.Trials
namespace DDF.Kernel.TextLogicBridge.Corpus
def blocks : List Block := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23].flatten
def payload := include_str "full.json"
def fingerprint := "b10c19c3de7dab29705445e4cd0dce9ae49f375681493afca166ef7e2d8f2acd"
end DDF.Kernel.TextLogicBridge.Corpus
